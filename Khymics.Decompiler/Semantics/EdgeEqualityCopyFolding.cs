using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record EdgeEqualityCopyFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 条件边上已知等于常量的那颗值，拷进汇合局部时写回常量。
///
/// AArch64 后端的冗余拷贝消除（RedundantCopyElimination）：<c>cbz w0, L</c> / <c>cmp w0, #c; b.eq L</c> 之后，L 的唯一前驱就是这次判定，
/// L 里把同一个寄存器再设成 0 / c 的 <c>mov</c> 多余，被删掉，值直接留在原寄存器里流进汇合。提升出来就是汇合局部在这条边上
/// 「拷贝被测的那颗值」：<c>if (num == 0) { num2 = num; } else { num2 = … ? 2 : 1; } return (PackRewardState)num2;</c>。
/// 中端 GVN 早已按等式把这条边上的 num 换成了常量，源码这里就是 c（<c>return PackRewardState.locked;</c>）；汇合值的各处定义
/// 都是常量，枚举定型、返回拆分才认得出来。
///
/// 只改汇合局部（至少两处定义）的裸拷贝 <c>y = r</c>，r 在拷贝处必等于常量 c：沿 CFG 前向传播「r == c」，条件分支的
/// <c>r == c</c> 真边、<c>r != c</c> 假边上加上这条事实，写 r 的赋值杀掉它，汇合处取各入边的交集（几条路都已知 r == c 才算——
/// GoogleLanguages.GetPluralType 里两处「返回 Zero」被合成一块，都靠 <c>n</c> 本身就是 0 省掉了 mov）。值换成按 r 定型的常量 c。
/// r 可以是局部，也可以是形参；取过地址的不跟踪。跳转表的后继按登记表算，算不出就整方法不动。
///
/// SSA 层的 <see cref="Analysis.EdgeZeroPhiInputPass"/> 做的是同一件事，但那里没有类型：<c>cbz w0</c> 只证明低 32 位是 0，
/// 调用写出的 x0、按 64 位用的 φ 都盖不住，只能放弃。到这里 r 与 y 已按元数据定了宽度：两边是同宽的整数（或枚举）时，
/// 测的位就是拷的位。判据只用 CFG、相等关系与位宽，不绑类型名、方法名或 Unity 版本。
/// </summary>
public static class EdgeEqualityCopyFolding
{
    public static EdgeEqualityCopyFoldingResult Apply(SemanticMethod method, Disassembly.JumpTableRegistry? jumpTables = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = new Dictionary<int, int>();
        var escaped = new HashSet<(bool Parameter, int Id)>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target })
            {
                definitions[target.Id] = definitions.GetValueOrDefault(target.Id) + 1;
            }

            CollectEscaped(statement, escaped);
        }

        static void CollectEscaped(SemanticStatement statement, HashSet<(bool Parameter, int Id)> escaped)
        {
            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                switch (node)
                {
                    case SemanticExpression.Unary { Operator: "&" or "ref" or "out" or "addr", Operand: var taken }
                        when Key(taken) is { } key:
                        escaped.Add(key);
                        break;
                    case SemanticExpression.AddressOf { Target: var addrTarget }:
                        if (Key(addrTarget) is { } addrKey)
                        {
                            escaped.Add(addrKey);
                        }

                        break;
                    case SemanticExpression.Call call:
                        if (call.StructureReturn is { } sret && Key(sret) is { } sretKey)
                        {
                            escaped.Add(sretKey);
                        }

                        for (var i = 0; !call.ParameterTypes.IsDefault && i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                        {
                            if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef && Key(call.Arguments[i]) is { } byRefKey)
                            {
                                escaped.Add(byRefKey);
                            }
                        }

                        break;
                    case SemanticExpression.NewObject newObj:
                        for (var i = 0; !newObj.ParameterTypes.IsDefault && i < newObj.Arguments.Length && i < newObj.ParameterTypes.Length; i++)
                        {
                            if (newObj.ParameterTypes[i] is TypeConstraint.ManagedByRef && Key(newObj.Arguments[i]) is { } byRefKey)
                            {
                                escaped.Add(byRefKey);
                            }
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic { StructureReturn: { } intrinsicSret }
                        when Key(intrinsicSret) is { } intrinsicSretKey:
                        escaped.Add(intrinsicSretKey);
                        break;
                    case SemanticExpression.Lambda lambda:
                        foreach (var inner in lambda.BodyStatements)
                        {
                            if (inner is SemanticStatement.Assign { Target: var written } && Key(written) is { } writtenKey)
                            {
                                escaped.Add(writtenKey);
                            }

                            CollectEscaped(inner, escaped);
                        }

                        break;
                }
            }
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var ids = blocks.Keys.ToHashSet();
        var successors = new Dictionary<int, IReadOnlyList<int>>();
        foreach (var block in method.Blocks)
        {
            if (SemanticJumpTables.Targets(block, jumpTables, ids) is not { } jumps)
            {
                return new EdgeEqualityCopyFoldingResult(method, 0);
            }

            successors[block.Id] = [.. SemanticReachability.Successors(block).Concat(jumps).Distinct()];
        }

        var predecessors = new Dictionary<int, List<int>>();
        foreach (var (id, targets) in successors)
        {
            foreach (var target in targets)
            {
                if (!predecessors.TryGetValue(target, out var list))
                {
                    list = [];
                    predecessors[target] = list;
                }

                list.Add(id);
            }
        }

        // 各块入口的事实：null 是「还没有路到过」（最乐观），入口块是空集；只会越变越少，迭代到不动点。
        var entries = new Dictionary<int, Facts?> { [method.EntryBlockId] = [] };
        var pending = new Queue<int>(method.Blocks.Select(block => block.Id));
        var queued = pending.ToHashSet();
        while (pending.TryDequeue(out var id))
        {
            queued.Remove(id);
            Facts? merged = id == method.EntryBlockId ? [] : null;
            foreach (var from in predecessors.GetValueOrDefault(id) ?? [])
            {
                if (entries.GetValueOrDefault(from) is not { } known)
                {
                    continue;
                }

                var edge = Refine(Transfer(known, blocks[from].Statements, escaped, out _), blocks[from], id, escaped);
                merged = merged is null ? edge : Meet(merged, edge);
            }

            if (merged is null || entries.GetValueOrDefault(id) is { } previous && Same(previous, merged))
            {
                continue;
            }

            entries[id] = merged;
            foreach (var next in successors[id])
            {
                if (queued.Add(next))
                {
                    pending.Enqueue(next);
                }
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            if (entries.GetValueOrDefault(block.Id) is not { Count: > 0 } facts)
            {
                continue;
            }

            Transfer(facts, block.Statements, escaped, out var replaced, definitions, method.ReturnType);
            if (replaced is { Count: > 0 })
            {
                var statements = block.Statements.ToBuilder();
                foreach (var (index, value) in replaced)
                {
                    statements[index] = value;
                }

                folded += replaced.Count;
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return folded == 0
            ? new EdgeEqualityCopyFoldingResult(method, 0)
            : new EdgeEqualityCopyFoldingResult(SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    private sealed class Facts : Dictionary<(bool Parameter, int Id), SemanticExpression.Constant>
    {
        public Facts()
        {
        }

        public Facts(IDictionary<(bool Parameter, int Id), SemanticExpression.Constant> other)
            : base(other)
        {
        }
    }

    /// <summary>
    /// 走过一串语句之后的事实：写 r 的赋值杀掉 r。给了 <paramref name="definitions"/> 时顺带记下要换的拷贝
    /// （汇合局部、同宽、r 此刻必等于常量）。
    /// </summary>
    private static Facts Transfer(
        Facts facts,
        ImmutableArray<SemanticStatement> statements,
        IReadOnlySet<(bool Parameter, int Id)> escaped,
        out List<(int Index, SemanticStatement Value)>? replaced,
        IReadOnlyDictionary<int, int>? definitions = null,
        TypeConstraint? returnType = null)
    {
        var current = new Facts(facts);
        replaced = null;
        for (var index = 0; index < statements.Length; index++)
        {
            // 同一个后端优化落在返回上：`cbz x0, L; … L: ret`，x0 已是 0，`mov x0, #0` 被删掉，返回整数的方法直接把测过的空引用当 0 返回
            // （`return _timer?.GetStartTimestamp() ?? 0`，g3 LoadingTimerManager）。以前发射成 `return (long)ToPointer(_timer)`。
            if (definitions is not null
                && returnType is TypeConstraint.Integer or TypeConstraint.Enum
                && statements[index] is SemanticStatement.Return { Value: { } returned } exit
                && (returned is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var cast] } ? cast : returned) is
                    { Type: TypeConstraint.ManagedReference or TypeConstraint.NativePointer } bare
                && Key(bare) is { } tested
                && current.TryGetValue(tested, out var zero)
                && (zero.Value is null || SemanticConstants.TryInt64(zero, out var bits) && bits == 0))
            {
                (replaced ??= []).Add((index, exit with
                {
                    Value = returnType is TypeConstraint.Integer { Width: 1 }
                        ? new SemanticExpression.Constant(false, returnType, exit.Evidence)
                        : new SemanticExpression.Constant(0L, returnType, exit.Evidence)
                }));
                continue;
            }

            if (statements[index] is not SemanticStatement.Assign assign)
            {
                continue;
            }

            if (definitions is not null
                && assign.Target is SemanticExpression.Local target
                && Key(assign.Value) is { } source
                && current.TryGetValue(source, out var constant)
                && definitions.GetValueOrDefault(target.Id) >= 2
                && Width(target.Type) is { } held
                && held == Width(assign.Value.Type))
            {
                (replaced ??= []).Add((index, assign with { Value = constant with { Type = assign.Value.Type } }));
            }

            if (Key(assign.Target) is { } written)
            {
                current.Remove(written);
            }
        }

        return current;
    }

    /// <summary>沿 <paramref name="from"/> 末尾的条件分支走到 <paramref name="to"/>：<c>r == c</c> 的真边、<c>r != c</c> 的假边上加上 r == c。</summary>
    private static Facts Refine(Facts facts, SemanticBlock from, int to, IReadOnlySet<(bool Parameter, int Id)> escaped)
    {
        if (EqualityOnEdge(from, to) is not { } fact
            || Key(fact.Tested) is not { } key
            || escaped.Contains(key))
        {
            return facts;
        }

        var refined = new Facts(facts) { [key] = fact.Constant };
        return refined;
    }

    private static Facts Meet(Facts left, Facts right)
    {
        var met = new Facts();
        foreach (var (key, constant) in left)
        {
            if (right.TryGetValue(key, out var other) && Equal(constant, other))
            {
                met[key] = constant;
            }
        }

        return met;
    }

    private static bool Same(Facts left, Facts right) =>
        left.Count == right.Count && left.All(item => right.TryGetValue(item.Key, out var other) && Equal(item.Value, other));

    private static bool Equal(SemanticExpression.Constant left, SemanticExpression.Constant right) =>
        SemanticConstants.TryInt64(left, out var a) && SemanticConstants.TryInt64(right, out var b) && a == b;

    /// <remarks>引用也跟踪（只会配上与 null 的比较，见 <see cref="IsInteger"/>）：返回整数的方法在空分支里把它当 0 返回。</remarks>
    private static (bool Parameter, int Id)? Key(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local local when Width(local.Type) is not null || IsReference(local.Type) => (false, local.Id),
            SemanticExpression.Parameter parameter when Width(parameter.Type) is not null || IsReference(parameter.Type) => (true, parameter.Index),
            _ => null
        };

    private static bool IsReference(TypeConstraint type) => type is TypeConstraint.ManagedReference or TypeConstraint.NativePointer;

    /// <summary>
    /// 走 <paramref name="from"/> 末尾的条件分支到 <paramref name="to"/> 时成立的 <c>r == c</c>：r 是局部或形参、c 是整数常量，
    /// 两条边指向同一块时什么也定不下。
    /// </summary>
    private static (SemanticExpression Tested, SemanticExpression.Constant Constant)? EqualityOnEdge(SemanticBlock from, int to)
    {
        if (from.Statements.IsEmpty
            || from.Statements[^1] is not SemanticStatement.ConditionalBranch
            {
                Condition: SemanticExpression.Binary { Operator: "==" or "!=" } test
            } branch
            || branch.TrueBlock == branch.FalseBlock
            || (test.Operator == "==" ? branch.TrueBlock : branch.FalseBlock) != to)
        {
            return null;
        }

        return (test.Left, test.Right) switch
        {
            (SemanticExpression.Local or SemanticExpression.Parameter, SemanticExpression.Constant constant) when IsInteger(test.Left, constant) =>
                (test.Left, constant),
            (SemanticExpression.Constant constant, SemanticExpression.Local or SemanticExpression.Parameter) when IsInteger(test.Right, constant) =>
                (test.Right, constant),
            _ => null
        };
    }

    private static bool IsInteger(SemanticExpression tested, SemanticExpression.Constant constant) =>
        Width(tested.Type) is not null
            ? SemanticConstants.TryInt64(constant, out _)
            : IsReference(tested.Type) && (constant.Value is null || SemanticConstants.TryInt64(constant, out var bits) && bits == 0);

    private static int? Width(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Integer integer => integer.Width,
            TypeConstraint.Enum enumeration => enumeration.Underlying.Width,
            _ => null
        };
}
