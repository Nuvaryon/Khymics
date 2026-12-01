using System.Collections;
using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record ValueSlotWebSplittingResult(SemanticMethod Method, int Split);

/// <summary>
/// 值类型局部的寿命分裂：同一个局部名下互不相干的几段生命期拆成各自的变量。
///
/// 帧变量恢复把栈槽收成局部；栈着色让几颗寿命不相交、类型相同的临时量共用一个槽，于是一颗值类型局部在这条路上被逐字段写
/// （<c>t.z = …; t.x = …</c>、写进它存储的 store）、在那条路上被整颗赋值。<c>Structuring.LocalWebSplitting</c> 只按整颗赋值算定义，
/// 被就地修改的值类型局部一律不拆；下游按「只赋值一次」看穿这颗局部的趟把另一条路上的整颗定义代了过来
/// （g1 PlayerHands.HandleHandsVisibility：同一格先后装右手、左手两颗 Euler 角，右手的 Euler 用了左手的值，发射成「未定义局部值」）。
/// 这里整颗赋值和盖满每个字节的一段访存是强定义；对它的字段写、写进它存储的访存、按引用 / 当值类型接收者交给调用都是部分定义——同时读它原来的值，不杀别的定义。
/// 按到达定义把同一处读到的定义连成 web，每个 web 改成各自的变量。
/// 不拆：在 lambda 里出现的、地址被拿去做别的（<c>ptr.add</c> 之类）的。判据只有数据流事实。
/// </summary>
public static class ValueSlotWebSplitting
{
    private sealed record Definition(int Local, int Block, int Index, bool Strong);

    public static ValueSlotWebSplittingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var candidates = Candidates(method);
        if (candidates.Count == 0)
        {
            return new ValueSlotWebSplittingResult(method, 0);
        }

        var coveringStores = CoveringStores(method, candidates, lookup);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var order = SemanticFlow.ReversePostOrder(method);
        var predecessors = SemanticFlow.Predecessors(method, includeExceptionEdges: true);
        var definitions = new List<Definition>();
        var at = new Dictionary<(int Block, int Index), List<int>>();
        foreach (var id in order)
        {
            var statements = blocks[id].Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                foreach (var (local, strong) in Defined(statements[index], candidates, coveringStores.GetValueOrDefault((id, index), -1)))
                {
                    if (!at.TryGetValue((id, index), out var list))
                    {
                        at[(id, index)] = list = [];
                    }

                    list.Add(definitions.Count);
                    definitions.Add(new Definition(local, id, index, strong));
                }
            }
        }

        // 每颗候选在入口处带一个「未定义」伪定义。
        var entryDefinition = new Dictionary<int, int>();
        foreach (var local in candidates.Order())
        {
            entryDefinition[local] = definitions.Count;
            definitions.Add(new Definition(local, -1, -1, true));
        }

        var total = definitions.Count;
        var byLocal = Enumerable.Range(0, total).GroupBy(d => definitions[d].Local).ToDictionary(group => group.Key, group => group.ToArray());
        var inSet = order.ToDictionary(id => id, _ => new BitArray(total));
        var outSet = order.ToDictionary(id => id, _ => new BitArray(total));
        var generated = new Dictionary<int, BitArray>();
        foreach (var id in order)
        {
            var all = new BitArray(total);
            for (var index = 0; index < blocks[id].Statements.Length; index++)
            {
                foreach (var d in at.GetValueOrDefault((id, index)) ?? [])
                {
                    all[d] = true;
                }
            }

            generated[id] = all;
        }

        foreach (var d in entryDefinition.Values)
        {
            inSet[method.EntryBlockId][d] = true;
        }

        var converged = false;
        for (var round = 0; round < 64 && !converged; round++)
        {
            converged = true;
            foreach (var id in order)
            {
                var incoming = new BitArray(inSet[id]);
                foreach (var predecessor in predecessors[id])
                {
                    if (!outSet.TryGetValue(predecessor, out var fromOut))
                    {
                        continue;
                    }

                    // 异常边：落地点看到的是受保护块里任何一处之后的状态。
                    incoming.Or(SemanticReachability.StatementSuccessors(blocks[predecessor]).Contains(id)
                        ? fromOut
                        : new BitArray(inSet[predecessor]).Or(generated[predecessor]));
                }

                if (!Same(incoming, inSet[id]))
                {
                    inSet[id] = incoming;
                    converged = false;
                }

                var current = new BitArray(inSet[id]);
                for (var index = 0; index < blocks[id].Statements.Length; index++)
                {
                    Step(current, at.GetValueOrDefault((id, index)), definitions, byLocal);
                }

                if (!Same(current, outSet[id]))
                {
                    outSet[id] = current;
                    converged = false;
                }
            }
        }

        if (!converged)
        {
            return new ValueSlotWebSplittingResult(method, 0);
        }

        var parent = Enumerable.Range(0, total).ToArray();
        int Find(int x)
        {
            while (parent[x] != x)
            {
                parent[x] = parent[parent[x]];
                x = parent[x];
            }

            return x;
        }

        void Union(int a, int b)
        {
            var (ra, rb) = (Find(a), Find(b));
            if (ra != rb)
            {
                parent[Math.Max(ra, rb)] = Math.Min(ra, rb);
            }
        }

        // 每句里读到的候选：并进到达它的全部定义；同一句里的部分定义也读它，并进同一个 web。读这一侧的 web 记在 readWeb 上。
        var readWeb = new Dictionary<(int Block, int Index, int Local), int>();
        foreach (var id in order)
        {
            var current = new BitArray(inSet[id]);
            var statements = blocks[id].Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                var defined = at.GetValueOrDefault((id, index)) ?? [];
                foreach (var local in Read(statements[index], candidates, coveringStores.GetValueOrDefault((id, index), -1)))
                {
                    var reaching = byLocal[local].Where(d => current[d]).ToList();
                    reaching.AddRange(defined.Where(d => !definitions[d].Strong && definitions[d].Local == local));
                    if (reaching.Count == 0)
                    {
                        continue;
                    }

                    foreach (var d in reaching.Skip(1))
                    {
                        Union(reaching[0], d);
                    }

                    readWeb[(id, index, local)] = reaching[0];
                }

                Step(current, defined, definitions, byLocal);
            }
        }

        // 分成两个以上 web 的候选才改名：第一个 web 留原编号，其余各起新编号。
        var nextLocal = NextLocalId(method);
        var renamed = new Dictionary<int, int>();
        var split = 0;
        foreach (var local in candidates)
        {
            var roots = byLocal[local].Where(d => definitions[d].Block >= 0).Select(Find).Distinct().OrderBy(root => root).ToList();
            if (roots.Count < 2)
            {
                continue;
            }

            split++;
            var keep = Find(entryDefinition[local]) is var entryRoot && roots.Contains(entryRoot) ? entryRoot : roots[0];
            foreach (var root in roots.Where(root => root != keep))
            {
                renamed[root] = nextLocal++;
            }
        }

        if (split == 0)
        {
            var scalarRetyped = RetypeConstantScalarValueSlots(method, lookup);
            return new ValueSlotWebSplittingResult(scalarRetyped, ReferenceEquals(scalarRetyped, method) ? 0 : 1);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var defined = at.GetValueOrDefault((block.Id, index)) ?? [];
                var next = Rename(statement, local =>
                {
                    var web = readWeb.TryGetValue((block.Id, index, local.Id), out var read)
                        ? read
                        : defined.FirstOrDefault(d => definitions[d].Local == local.Id, -1);
                    return web >= 0 && renamed.TryGetValue(Find(web), out var fresh) ? fresh : local.Id;
                }, defined, definitions, renamed, Find);
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        var result = AccessPathFolding.WithBlocks(method, method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id) ?? block).ToList());
        result = RetypeConstantScalarValueSlots(result, lookup);
        return new ValueSlotWebSplittingResult(result, split);
    }

    /// <summary>
    /// Clang 栈着色会让生命周期不相交的 <c>&gt;8</c> 字节结构体与标量标志（<c>bool</c> / <c>int</c>）共用同一帧槽；
    /// 拆成独立 web 后，只装标量整数常量的那份 web 仍沿用结构体的 <c>ManagedValue</c> 标注，发射出 <c>ToPointer(structLocal) != 0</c>。
    /// 依据 AAPCS64 / ARM64 物理布局不变量：<c>&gt;8</c> 字节的值类型不可能由非零整数常量赋值，若某个值类型局部全部定义都是整数常量
    /// （至少一处非零）、且从未被读字段、取址、参与原始访存或作为值类型实参/接收者/返回值使用，则安全降回标量 <c>bool</c> / <c>i32</c>。
    /// </summary>
    internal static SemanticMethod RetypeConstantScalarValueSlots(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        if (lookup is null)
        {
            return method;
        }

        var context = method.Method.DeclaringType;
        var valueTypes = new Dictionary<int, TypeConstraint.ManagedValue>();
        var constants = new Dictionary<int, List<long>>();
        var disqualified = new HashSet<int>();
        var usedAsBool = new HashSet<int>();

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs })
            {
                if (target.Type is TypeConstraint.ManagedValue mv)
                {
                    valueTypes.TryAdd(target.Id, mv);
                }

                if (SemanticConstants.TryInt64(rhs, out var bits))
                {
                    if (!constants.TryGetValue(target.Id, out var list))
                    {
                        constants[target.Id] = list = [];
                    }

                    list.Add(bits);
                }
                else
                {
                    disqualified.Add(target.Id);
                }
            }
            else if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field targetField }
                && Root(targetField) is SemanticExpression.Local { Id: var writtenFieldRoot })
            {
                disqualified.Add(writtenFieldRoot);
            }
            else if (statement is SemanticStatement.StoreIntrinsic store)
            {
                foreach (var local in store.Arguments.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
                {
                    disqualified.Add(local.Id);
                }
            }
            else if (statement is SemanticStatement.Return { Value: { } retVal }
                && method.ReturnType is TypeConstraint.ManagedValue)
            {
                foreach (var local in SemanticExpressionWalk.All(retVal).OfType<SemanticExpression.Local>())
                {
                    disqualified.Add(local.Id);
                }
            }

            if (statement is SemanticStatement.ConditionalBranch { Condition: var cond })
            {
                if (cond is SemanticExpression.Local condLocal)
                {
                    usedAsBool.Add(condLocal.Id);
                }
                else if (cond is SemanticExpression.Unary { Operator: "!", Operand: SemanticExpression.Local notLocal })
                {
                    usedAsBool.Add(notLocal.Id);
                }
                else if (cond is SemanticExpression.Binary { Operator: "==" or "!=", Left: SemanticExpression.Local eqL, Right: var eqR }
                    && SemanticConstants.TryInt64(eqR, out var eqZ) && eqZ == 0)
                {
                    usedAsBool.Add(eqL.Id);
                }
            }

            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                switch (expr)
                {
                    case SemanticExpression.Local { Type: TypeConstraint.ManagedValue mv } local:
                        valueTypes.TryAdd(local.Id, mv);
                        break;
                    case SemanticExpression.Field { Receiver: { } fieldRecv }:
                        if (Root(fieldRecv) is SemanticExpression.Local { Id: var fieldRoot })
                        {
                            disqualified.Add(fieldRoot);
                        }
                        break;
                    case SemanticExpression.Unary { Operator: "&" or "ref" or "out", Operand: SemanticExpression.Local addrLocal }:
                        disqualified.Add(addrLocal.Id);
                        break;
                    case SemanticExpression.Unary { Operator: "!", Operand: SemanticExpression.Local negLocal }:
                        usedAsBool.Add(negLocal.Id);
                        break;
                    case SemanticExpression.Call call:
                        if (call.Receiver is { } recv && Root(recv) is SemanticExpression.Local { Id: var recvId })
                        {
                            disqualified.Add(recvId);
                        }

                        for (var i = 0; i < call.Arguments.Length; i++)
                        {
                            if (Root(call.Arguments[i]) is SemanticExpression.Local { Id: var argId }
                                && (call.ParameterTypes.IsDefaultOrEmpty
                                    || i >= call.ParameterTypes.Length
                                    || call.ParameterTypes[i] is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef))
                            {
                                disqualified.Add(argId);
                            }
                        }
                        break;
                    case SemanticExpression.NewObject created:
                        foreach (var arg in created.Arguments)
                        {
                            if (Root(arg) is SemanticExpression.Local { Id: var argId })
                            {
                                disqualified.Add(argId);
                            }
                        }
                        break;
                    case SemanticExpression.RuntimeIntrinsic intrinsic:
                        foreach (var arg in intrinsic.Arguments)
                        {
                            if (arg is SemanticExpression.Local { Id: var argId })
                            {
                                disqualified.Add(argId);
                            }
                        }
                        break;
                }
            }
        }

        var retypes = new Dictionary<int, TypeConstraint>();
        foreach (var (id, mv) in valueTypes)
        {
            if (disqualified.Contains(id)
                || !constants.TryGetValue(id, out var values)
                || values.Count == 0
                || !values.Any(v => v != 0)
                || lookup.UnboxedInstanceSize(mv.Type, context) is not > 8)
            {
                continue;
            }

            var isBool = usedAsBool.Contains(id) && values.All(v => v is 0 or 1);
            retypes[id] = isBool
                ? new TypeConstraint.Integer(1, Signedness.Unsigned, mv.Evidence)
                : new TypeConstraint.Integer(32, Signedness.Unknown, mv.Evidence);
        }

        if (retypes.Count == 0)
        {
            return method;
        }

        return SemanticExpressionMap.Map(method, expr =>
            expr is SemanticExpression.Local local && retypes.TryGetValue(local.Id, out var scalarType)
                ? local with { Type = scalarType }
                : expr);
    }

    /// <summary>值类型、在 lambda 里不出现、不被拿去做地址运算的局部。</summary>
    private static HashSet<int> Candidates(SemanticMethod method)
    {
        var valueLocals = new HashSet<int>();
        var excluded = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            // 指向调用方 ref/out 形参存储的指针别名局部不是独立帧槽，绝不能切开。
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local aliasLocal,
                    Value: SemanticExpression.Parameter byRefParam
                }
                && ByRefParameterAccessFolding.IsByRef(byRefParam))
            {
                excluded.Add(aliasLocal.Id);
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                switch (expression)
                {
                    case SemanticExpression.Local { Type: TypeConstraint.ManagedValue } local:
                        valueLocals.Add(local.Id);
                        break;
                    case SemanticExpression.Lambda lambda:
                        foreach (var captured in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
                        {
                            excluded.Add(captured.Id);
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.subtract" or "arm64.add" or "arm64.sub" } address:
                        foreach (var operand in address.Arguments.OfType<SemanticExpression.Local>())
                        {
                            excluded.Add(operand.Id);
                        }

                        break;
                    case SemanticExpression.Binary { Operator: "+" or "-" } arithmetic:
                        foreach (var operand in new[] { arithmetic.Left, arithmetic.Right }.OfType<SemanticExpression.Local>())
                        {
                            excluded.Add(operand.Id);
                        }

                        break;
                }
            }
        }

        valueLocals.ExceptWith(excluded);
        return valueLocals;
    }

    /// <summary>
    /// 一段访存把这颗值的每个字节都重写了，中间没人读它（<c>str d0, [sp]; str s1, [sp, #8]</c> 按 lane 拆开之后是三次 4 字节的写）：和整颗赋值一样是新的一颗值，
    /// 这一段的第一句就是强定义。返回（块、句）→ 局部。量不出类型大小的不算。
    /// </summary>
    private static Dictionary<(int Block, int Index), int> CoveringStores(SemanticMethod method, HashSet<int> candidates, IInstanceFieldLookup? lookup)
    {
        var result = new Dictionary<(int Block, int Index), int>();
        if (lookup is null)
        {
            return result;
        }

        foreach (var block in method.Blocks)
        {
            var runs = new Dictionary<int, (int First, List<(long Start, long End)> Written)>();
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var written = WrittenRange(statement, candidates);
                var mentioned = SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>().Where(local => candidates.Contains(local.Id)).ToList();
                foreach (var local in mentioned.Select(local => local.Id).Distinct())
                {
                    if (written is not { } range
                        || range.Local != local
                        || mentioned.Count(item => item.Id == local) != 1
                        || mentioned.First(item => item.Id == local).Type is not TypeConstraint.ManagedValue { Type: var type }
                        || lookup.UnboxedInstanceSize(type) is not { } size)
                    {
                        runs.Remove(local);
                        continue;
                    }

                    if (!runs.TryGetValue(local, out var run))
                    {
                        runs[local] = run = (index, []);
                    }

                    run.Written.Add((range.Start, range.End));
                    if (Covers(run.Written, size))
                    {
                        result[(block.Id, run.First)] = local;
                        runs.Remove(local);
                    }
                }
            }
        }

        return result;
    }

    private static (int Local, long Start, long End)? WrittenRange(SemanticStatement statement, HashSet<int> candidates)
    {
        // 搬 / 填内存的库函数（memcpy / memmove / memset）：目的起的 n 个字节整段被重写，不读目的原来的内容。
        // 目的正好是这颗局部的存储、n 是常数时就是写它的 [0, n)——盖满整颗就和整颗赋值一样是新的一颗值
        // （按值传大结构体前的调用方拷贝：`memcpy(&临时量, &源, sizeof)`，同一格先后借给两次拷贝时各是各的值）。
        if ((statement switch
            {
                SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic routine } => routine,
                SemanticStatement.Assign { Target: SemanticExpression.Local result, Value: SemanticExpression.RuntimeIntrinsic routine } when !candidates.Contains(result.Id) => routine,
                _ => null
            }) is { Name: "call.memcpy" or "call.memmove" or "call.memset" or "call.__memcpy_chk" or "call.__memmove_chk" or "call.__memset_chk", Arguments: [SemanticExpression.Local destination, _, var count, ..] }
            && candidates.Contains(destination.Id)
            && SemanticConstants.TryInt64(count, out var bytes)
            && bytes > 0)
        {
            return (destination.Id, 0, bytes);
        }

        if (statement is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments: var arguments } store)
        {
            return null;
        }

        var (target, values, offset) = arguments switch
        {
            [_, SemanticExpression.Local one] => (one, 1, 0L),
            [_, SemanticExpression.Local one, var at] when SemanticConstants.TryInt64(at, out var known) => (one, 1, known),
            [_, _, SemanticExpression.Local two] => (two, 2, 0L),
            [_, _, SemanticExpression.Local two, var at] when SemanticConstants.TryInt64(at, out var known) => (two, 2, known),
            _ => (null, 0, 0L)
        };
        if (target is null || !candidates.Contains(target.Id))
        {
            return null;
        }

        long width = store.AccessWidth > 0
            ? store.AccessWidth
            : values == 1 && arguments[0].Type is TypeConstraint.Float { Width: 32 or 64 } floating ? floating.Width / 8 : 0;
        return width > 0 ? (target.Id, offset, offset + width) : null;
    }

    private static bool Covers(List<(long Start, long End)> written, int size)
    {
        var reached = 0L;
        foreach (var (start, end) in written.OrderBy(range => range.Start))
        {
            if (start > reached)
            {
                return false;
            }

            reached = Math.Max(reached, end);
        }

        return size > 0 && reached >= size;
    }

    /// <summary>一句里对候选的定义：整颗赋值、盖满整颗的那段访存的第一句是强定义；字段写、写进存储的访存、按引用 / 当值类型接收者交给调用是部分定义。</summary>
    private static IEnumerable<(int Local, bool Strong)> Defined(SemanticStatement statement, HashSet<int> candidates, int covered)
    {
        var seen = new HashSet<(int, bool)>();
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local whole } && candidates.Contains(whole.Id))
        {
            seen.Add((whole.Id, true));
        }

        if (covered >= 0)
        {
            seen.Add((covered, true));
        }

        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field field } && Root(field) is SemanticExpression.Local { Id: var root } && candidates.Contains(root))
        {
            seen.Add((root, false));
        }

        if (statement is SemanticStatement.StoreIntrinsic store)
        {
            foreach (var local in store.Arguments.Select(Root).OfType<SemanticExpression.Local>().Where(local => candidates.Contains(local.Id)))
            {
                seen.Add((local.Id, false));
            }
        }

        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            if (expression is SemanticExpression.Call call)
            {
                if (call.Receiver is { } receiver && Root(receiver) is SemanticExpression.Local { Id: var receiverId } && candidates.Contains(receiverId))
                {
                    seen.Add((receiverId, false));
                }

                for (var index = 0; index < call.Arguments.Length; index++)
                {
                    if (Root(call.Arguments[index]) is SemanticExpression.Local { Id: var argumentId }
                        && candidates.Contains(argumentId)
                        && (call.ParameterTypes.IsDefaultOrEmpty || index >= call.ParameterTypes.Length || call.ParameterTypes[index] is TypeConstraint.ManagedByRef))
                    {
                        seen.Add((argumentId, false));
                    }
                }
            }
            else if (expression is SemanticExpression.RuntimeIntrinsic { Name: var name } intrinsic && name.StartsWith("call.", StringComparison.Ordinal))
            {
                foreach (var local in intrinsic.Arguments.Select(Root).OfType<SemanticExpression.Local>().Where(local => candidates.Contains(local.Id)))
                {
                    seen.Add((local.Id, false));
                }
            }
        }

        // 同一句里既整颗赋值又部分写同一颗：按整颗算。
        return seen.Where(item => item.Item2 || !seen.Contains((item.Item1, true)));
    }

    /// <summary>一句里读到的候选（整颗赋值的目标本身不算读；其余出现都算，部分写也读原来的值）。</summary>
    private static IEnumerable<int> Read(SemanticStatement statement, HashSet<int> candidates, int covered)
    {
        var target = statement is SemanticStatement.Assign { Target: SemanticExpression.Local whole } ? whole : null;
        return SemanticExpressionWalk.All(statement)
            .OfType<SemanticExpression.Local>()
            .Where(local => !ReferenceEquals(local, target) && local.Id != covered && candidates.Contains(local.Id))
            .Select(local => local.Id)
            .Distinct();
    }

    private static void Step(BitArray current, List<int>? defined, List<Definition> definitions, Dictionary<int, int[]> byLocal)
    {
        if (defined is null)
        {
            return;
        }

        foreach (var d in defined)
        {
            if (definitions[d].Strong)
            {
                foreach (var other in byLocal[definitions[d].Local])
                {
                    current[other] = false;
                }
            }
        }

        foreach (var d in defined)
        {
            current[d] = true;
        }
    }

    /// <summary>
    /// 改名：整颗赋值的目标按它自己那条定义的 web；其余出现按这一句读到的 web。
    /// </summary>
    private static SemanticStatement Rename(
        SemanticStatement statement,
        Func<SemanticExpression.Local, int> readName,
        List<int> defined,
        List<Definition> definitions,
        Dictionary<int, int> renamed,
        Func<int, int> find)
    {
        SemanticExpression.Local? wholeTarget = statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } ? target : null;
        var targetName = wholeTarget is null
            ? -1
            : defined.Where(d => definitions[d].Local == wholeTarget.Id && definitions[d].Strong)
                .Select(d => renamed.TryGetValue(find(d), out var fresh) ? fresh : wholeTarget.Id)
                .DefaultIfEmpty(wholeTarget.Id)
                .First();
        var mapped = SemanticExpressionRewrite.Statement(statement, expression =>
            expression is SemanticExpression.Local local && !ReferenceEquals(local, wholeTarget) && readName(local) is var name && name != local.Id
                ? local with { Id = name }
                : expression);
        return wholeTarget is not null && targetName != wholeTarget.Id && mapped is SemanticStatement.Assign assign
            ? assign with { Target = wholeTarget with { Id = targetName } }
            : mapped;
    }

    private static SemanticExpression Root(SemanticExpression expression)
    {
        var current = expression;
        while (current is SemanticExpression.Field { Receiver: { } receiver })
        {
            current = receiver;
        }

        return current;
    }

    private static bool Same(BitArray left, BitArray right)
    {
        for (var index = 0; index < left.Length; index++)
        {
            if (left[index] != right[index])
            {
                return false;
            }
        }

        return true;
    }

    private static int NextLocalId(SemanticMethod method) =>
        method.Blocks.SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
}
