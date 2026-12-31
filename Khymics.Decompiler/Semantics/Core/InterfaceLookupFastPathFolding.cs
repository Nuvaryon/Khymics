using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record InterfaceLookupFastPathFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// libil2cpp 的 <c>GetInterfaceInvokeDataFromVTable(obj, itf, slot)</c> 内联后的快路径：
/// <c>klass = obj-&gt;klass; if (klass-&gt;interface_offsets_count == 0) goto 慢路径;</c> 再在 <c>klass-&gt;interfaceOffsets</c> 里逐项找
/// <c>interfaceType == itf</c>，找到就取 <c>klass-&gt;vtable[offset + slot]</c>，找不到落到慢路径
/// <c>GetInterfaceInvokeDataFromVTableSlowPath(obj, itf, slot)</c>。慢路径自己就算得出同一项（它先做同样的查找，再补上协变 / 逆变），
/// 所以整段就是那一次 helper 调用。
/// <para>
/// 以前只认得慢路径：调用按慢路径 helper 折回成接口调用之后，扫描循环算出的值没人读，却因为是循环删不掉，留成一串
/// <c>load.unknown(klass, interface_offsets_count)</c> / <c>load.unknown(p, -8)</c>（AnyRPG，Unity 2022.3.62 的 clang 把快路径内联进了每个调用点）。
/// 这里把判零分支直接接到慢路径：扫描循环没了来路，由可达性清掉；后面的接口分派只看到 helper 调用。
/// </para>
/// 判据只看 IR 与画像位移：分支比的是 <c>load(load(obj), interface_offsets_count)</c> 与 0；为零的一侧沿无条件跳转几块之内是同一个 obj 上的
/// 接口 helper 调用；不为零的一侧几块之内读 <c>load(klass, interfaceOffsets)</c>。不看类型名、方法名。
/// </summary>
public static class InterfaceLookupFastPathFolding
{
    private const int MaxChain = 6;

    /// <summary>IL2CPP_TRACE_IFASTPATH=1：每个「接口表计数判零」分支的三条判据（obj、为零一侧走到慢路径、不为零一侧扫表）。</summary>
    private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_IFASTPATH") == "1";

    public static InterfaceLookupFastPathFoldingResult Apply(SemanticMethod method, IStaticFieldLookup? layout)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (layout is not { InterfaceOffsetsCountDisplacement: { } count, InterfaceOffsetsDisplacement: { } table })
        {
            return new InterfaceLookupFastPathFoldingResult(method, 0);
        }

        var definitions = SemanticDefinitions.Collect(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            // 计数局部在扫描循环里还会递减，不在单定义表里：判零读的是本块分支前最后那次赋值。
            if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
                || ZeroCountTest(InBlock(branch.Condition, block), definitions, count) is not var (klass, zeroWhenTrue))
            {
                continue;
            }

            var (zero, other) = zeroWhenTrue ? (branch.TrueBlock, branch.FalseBlock) : (branch.FalseBlock, branch.TrueBlock);
            if (s_trace)
            {
                var tracedOwner = KlassOwner(klass, definitions);
                Console.Error.WriteLine(
                    $"[ifastpath] {method.Method} B{block.Id} zero=B{zero} other=B{other} owner={(tracedOwner is null ? "-" : SemanticDump.Expression(tracedOwner))}"
                    + $" slow={(tracedOwner is not null && ReachesSlowPath(block, zero, tracedOwner, blocks, definitions))}"
                    + $" scan={ScansInterfaceTable(other, klass, blocks, definitions, table)}");
            }

            if (KlassOwner(klass, definitions) is not { } owner
                || !ReachesSlowPath(block, zero, owner, blocks, definitions)
                || !ScansInterfaceTable(other, klass, blocks, definitions, table))
            {
                continue;
            }

            rewritten[block.Id] = block with
            {
                Statements = [.. block.Statements[..^1], new SemanticStatement.Branch(zero, branch.Evidence)]
            };
        }

        return rewritten.Count == 0
            ? new InterfaceLookupFastPathFoldingResult(method, 0)
            : new InterfaceLookupFastPathFoldingResult(SemanticReachability.KeepReachable(method, rewritten), rewritten.Count);
    }

    /// <summary>条件里的局部换成本块分支前对它的最后一次赋值（那就是分支处读到的值）；块里没赋过的不动。</summary>
    private static SemanticExpression InBlock(SemanticExpression condition, SemanticBlock block) =>
        SemanticExpressionRewrite.Expression(condition, expression =>
            expression is SemanticExpression.Local { Id: var id }
            && block.Statements[..^1].LastOrDefault(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target } } && target == id)
                is SemanticStatement.Assign { Value: var value }
                ? value
                : expression);

    /// <summary><c>load(K, interface_offsets_count) == 0</c>（或 <c>!= 0</c>、取反）：K 与「为真时是不是计数为零」。</summary>
    private static (SemanticExpression Klass, bool ZeroWhenTrue)? ZeroCountTest(
        SemanticExpression condition,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long count)
    {
        var inverted = false;
        while (condition is SemanticExpression.Unary { Operator: "!" } negated)
        {
            inverted = !inverted;
            condition = negated.Operand;
        }

        if (condition is not SemanticExpression.Binary { Operator: "==" or "!=" } compare)
        {
            return null;
        }

        foreach (var (read, zero) in new[] { (compare.Left, compare.Right), (compare.Right, compare.Left) })
        {
            if (SemanticConstants.TryInt64(zero, out var value)
                && value == 0
                && Load(read, definitions) is ({ } klass, var offset)
                && offset == count)
            {
                return (klass, (compare.Operator == "==") != inverted);
            }
        }

        return null;
    }

    /// <summary><c>load.unknown(base, offset)</c>（局部沿定义展开；单实参是位移 0）。</summary>
    private static (SemanticExpression Base, long Offset)? Load(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = Unwrap(expression, definitions);
        return current switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var target] } => (target, 0),
            SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var target, var offset] }
                when SemanticConstants.TryInt64(offset, out var displacement) => (target, displacement),
            _ => null
        };
    }

    /// <summary>K 是 <c>load(obj)</c>（对象头里的 klass）时的 obj。</summary>
    private static SemanticExpression? KlassOwner(SemanticExpression klass, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        Load(klass, definitions) is ({ } owner, 0) ? owner : null;

    /// <summary>
    /// 为零的一侧沿无条件跳转几块之内，有一次同一个对象上的接口 helper 调用（慢路径）。
    /// clang 常把几处慢路径的尾部并成一块：各自先把 obj、itf 拷进约定的寄存器再跳进去，所以 helper 的实参要按这条路上的拷贝认回来。
    /// </summary>
    private static bool ReachesSlowPath(
        SemanticBlock branchBlock,
        int start,
        SemanticExpression owner,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var copies = new Dictionary<int, SemanticExpression>();
        SemanticExpression Along(SemanticExpression expression) =>
            expression is SemanticExpression.Local { Id: var id } && copies.TryGetValue(id, out var value) ? value : expression;

        // 分支前同块可能先把 receiver 拷进跨臂共享的 PHI 寄存器（如 Clang 合并多处慢路径入口时 `x0 = obj; cbz x9, B_slow`）：
        // 先用分支块前序纯拷贝（局部/形参）预热拷贝映射，确保进入共享慢路径块时能沿该边还原出真实的 owner，
        // 同时不展开 `obj = Call(...)` 定义，保留单定义局部号供 Same() 精确相等判定。
        foreach (var statement in branchBlock.Statements[..^1])
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Id: var id },
                    Value: (SemanticExpression.Local or SemanticExpression.Parameter) and var value
                })
            {
                copies[id] = Along(value);
            }
        }

        var current = start;
        for (var step = 0; step < 6 && blocks.TryGetValue(current, out var block); step++)
        {
            foreach (var statement in block.Statements)
            {
                var expr = statement switch
                {
                    SemanticStatement.Assign { Value: var assigned } => assigned,
                    SemanticStatement.Expression { Value: var evaluated } => evaluated,
                    _ => null
                };
                if (expr is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Interface, Arguments: [var target, _, _, ..] }
                    && Same(Along(target), owner, definitions))
                {
                    return true;
                }

                if (expr is SemanticExpression.Call { Receiver: { } callTarget }
                    && Same(Along(callTarget), owner, definitions))
                {
                    return true;
                }

                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id }, Value: var value })
                {
                    copies[id] = Along(value);
                }
            }

            if (block.Statements.LastOrDefault() is not SemanticStatement.Branch { TargetBlock: var next })
            {
                return false;
            }

            current = next;
        }

        return false;
    }

    /// <summary>不为零的一侧几块之内读 <c>load(K, interfaceOffsets)</c>：确实是快路径的扫描。</summary>
    private static bool ScansInterfaceTable(
        int start,
        SemanticExpression klass,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long table)
    {
        var current = start;
        for (var step = 0; step < MaxChain && blocks.TryGetValue(current, out var block); step++)
        {
            if (block.Statements.SelectMany(SemanticExpressionWalk.All).Any(node =>
                    node is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var target, var offset] }
                    && SemanticConstants.TryInt64(offset, out var displacement)
                    && displacement == table
                    && Same(target, klass, definitions)))
            {
                return true;
            }

            if (block.Statements.LastOrDefault() is not SemanticStatement.Branch { TargetBlock: var next })
            {
                return false;
            }

            current = next;
        }

        return false;
    }

    /// <summary>
    /// 两边是不是同一颗值。沿定义展开的每一层先比局部号：同一颗单赋值局部就是同一颗值，不必（也不能）再往下比它的定义——
    /// 接收者是一次调用的结果时（<c>element.style</c> 交回的 <c>IStyle</c>），展开之后两边是「两次调用」，结构上比不出相同，
    /// 以前这种接收者的快路径一律认不出：判零分支落到类初始化守卫那一趟被折向扫描一侧，循环留成一串
    /// <c>load.unknown(klass, interface_offsets_count)</c>（UIElements 前 90 个类型里 14 处）。
    /// </summary>
    private static bool Same(SemanticExpression left, SemanticExpression right, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var seen = new HashSet<int>();
        var current = left;
        for (var depth = 0; depth < 8 && current is SemanticExpression.Local { Id: var id }; depth++)
        {
            seen.Add(id);
            if (!definitions.TryGetValue(id, out var definition))
            {
                break;
            }

            current = definition;
        }

        current = right;
        for (var depth = 0; depth < 8 && current is SemanticExpression.Local { Id: var id }; depth++)
        {
            if (seen.Contains(id))
            {
                return true;
            }

            if (!definitions.TryGetValue(id, out var definition))
            {
                break;
            }

            current = definition;
        }

        return SemanticDefinitions.StructurallyEqual(Unwrap(left, definitions), Unwrap(right, definitions));
    }

    private static SemanticExpression Unwrap(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression;
        for (var depth = 0; depth < 12; depth++)
        {
            if (current is SemanticExpression.Local { Id: var id } && definitions.TryGetValue(id, out var definition))
            {
                current = definition;
                continue;
            }

            // Unity 6000 Clang 对 `ldrh w9, [klass, #interface_offsets_count]` 常生成 64 位 `cbz x9, slow`，
            // 语义层降为 `zero_extend(load.unknown(klass, count)) == 0`；剥离位宽/无损转型包装以恢复原读取。
            if (current is SemanticExpression.Unary
                {
                    Operator: "zero_extend" or "sign_extend" or "cast" or "truncate" or "copy" or "int_convert" or "uint_convert",
                    Operand: var inner
                })
            {
                current = inner;
                continue;
            }

            break;
        }

        return current;
    }
}
