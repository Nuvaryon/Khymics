using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public static partial class AccessPathFolding
{
    /// <summary>
    /// il2cpp 的 <c>a[i] = b[j]</c>：元素先整颗抄进帧上的临时（<c>memcpy(sp + 24, &amp;b[j], n)</c>），紧接着抄到目的（<c>memcpy(&amp;a[i], sp + 24, n)</c>）。
    /// 这段帧在方法里没有别的地址落进来时，两次就是一次 <c>memcpy(&amp;a[i], &amp;b[j], n)</c>，下面按整颗赋值收。
    /// </summary>
    private static SemanticMethod ForwardFrameBlockCopies(SemanticMethod method)
    {
        Dictionary<int, SemanticExpression>? definitions = null;
        Dictionary<int, SemanticBlock>? rewritten = null;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements;
            for (var index = statements.Length - 2; index >= 0; index--)
            {
                if (statements[index] is not SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy" or "call.memmove", Arguments: [var temporary, var source, var length] } first }
                    || statements[index + 1] is not SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy" or "call.memmove", Arguments: [var target, var again, var repeated] } second } copy
                    || !AccessPathFacts.TryInteger(length, out var size)
                    || !AccessPathFacts.TryInteger(repeated, out var same)
                    || size != same)
                {
                    continue;
                }

                definitions ??= method.Blocks
                    .SelectMany(item => item.Statements)
                    .OfType<SemanticStatement.Assign>()
                    .Where(assign => assign.Target is SemanticExpression.Local)
                    .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
                    .Where(group => group.Count() == 1)
                    .ToDictionary(group => group.Key, group => group.First().Value);
                if (FrameAddressSlotFolding.FrameOffset(temporary, definitions, 0) is not { } start
                    || FrameAddressSlotFolding.FrameOffset(again, definitions, 0) != start
                    || TouchesFrameRange(method, start, start + size, [temporary, again], definitions))
                {
                    continue;
                }

                // 经帧临时槽中转的两次 memcpy 若直接合并为单次拷贝，源与目的可能重叠（例如数组内移位拷贝），
                // 必须使用重叠安全的 call.memmove 语义而非未定义行为的 call.memcpy！
                statements = statements.RemoveAt(index).SetItem(index, copy with { Value = second with { Name = "call.memmove", Arguments = [target, source, length] } });
                rewritten ??= [];
                rewritten[block.Id] = block with { Statements = statements };
            }
        }

        return rewritten is null ? method : WithBlocks(method, method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block)));
    }

    /// <summary>方法里除这几个实参之外有没有地址落进帧区间（裸地址、或基址加常数位移的读写）。</summary>
    private static bool TouchesFrameRange(
        SemanticMethod method,
        long start,
        long end,
        SemanticExpression[] except,
        Dictionary<int, SemanticExpression> definitions)
    {
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            // 直接检查 StoreIntrinsic 语句本身的完整写入区间 [storeStart, storeStart + width)，
            // 而非在表达式节点上匹配永远命不中的 RuntimeIntrinsic("store.*")。
            if (statement is SemanticStatement.StoreIntrinsic { Arguments.Length: >= 2 } store)
            {
                var hasDisp = store.Arguments.Length >= 3 && AccessPathFacts.TryInteger(store.Arguments[^1], out _);
                var disp = hasDisp && AccessPathFacts.TryInteger(store.Arguments[^1], out var d) ? d : 0L;
                var addrExpr = hasDisp ? store.Arguments[^2] : store.Arguments[^1];
                if (!except.Any(item => ReferenceEquals(item, addrExpr))
                    && FrameAddressSlotFolding.FrameOffset(addrExpr, definitions, 0) is { } storeBase)
                {
                    var storeStart = unchecked(storeBase + disp);
                    var storeEnd = unchecked(storeStart + FrameByteIntervals.ConservativeStoreWidth(store));
                    if (storeStart < end && start < storeEnd)
                    {
                        return true;
                    }
                }
            }

            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                if (Touches(root))
                {
                    return true;
                }
            }
        }

        return false;

        bool Touches(SemanticExpression expression)
        {
            if (except.Any(item => ReferenceEquals(item, expression)))
            {
                return false;
            }

            if (FrameAddressSlotFolding.FrameOffset(expression, definitions, 0) is { } offset && offset >= start && offset < end)
            {
                return true;
            }

            if (expression is SemanticExpression.RuntimeIntrinsic { Arguments: [var address, .. var rest] } access
                && access.Name.StartsWith("load.", StringComparison.Ordinal)
                && rest.Length <= 1
                && (rest.Length == 0 || AccessPathFacts.TryInteger(rest[0], out _)))
            {
                var at = rest.Length == 1 && AccessPathFacts.TryInteger(rest[0], out var disp) ? disp : 0L;
                if (FrameAddressSlotFolding.FrameOffset(address, definitions, 0) is { } based)
                {
                    var loadStart = unchecked(based + at);
                    var loadEnd = unchecked(loadStart + FrameByteIntervals.ConservativeLoadWidth(access));
                    if (loadStart < end && start < loadEnd)
                    {
                        return true;
                    }
                }
            }

            return SemanticExpressionWalk.Children(expression).Any(Touches);
        }
    }

    /// <summary>
    /// 末尾的范式：<c>memcpy(目的, 源, n)</c> 两头各是一颗值类型的存储（值类型的左值出现在地址位置上只能是它的存储，或地址按访问路径恰落在某个槽的起点）、
    /// 类型相同、n 正好是它的体积时，就是赋值 <c>目的 = 源</c>（il2cpp 的结构体赋值本来就生成这一句）。
    /// 判据就是 <see cref="TryBlockCopy"/> 的那一条，只是用语义阶段末尾的事实再判一遍：前面各趟把操作数解成左值 / 把地址局部认成形参的时机不一
    /// （帧变量恢复、快照转发、访问路径各在各的时刻），当时看到的还是裸地址，之后没人回头
    /// （game_10 BattleData.ApplyLevelLoadRequest 的 <c>memcpy(local, request 的拷贝 + 24, 200)</c>）。两头都是局部的同样算——到这里不会再有别的趟接手。
    /// </summary>
    public static SemanticMethod NormalizeValueBlockCopies(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null
            || !method.Blocks.SelectMany(block => block.Statements).Any(IsBlockCopy))
        {
            return method;
        }

        var resolver = new AccessPathResolver(lookup, method.Method.DeclaringType);
        var facts = new AccessPathFacts(method, lookup);
        var evaluator = new AddressEvaluator(facts) { ChunkCopied = ChunkCopiedLocals(method, facts) };
        Dictionary<int, SemanticBlock>? rewritten = null;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (!IsBlockCopy(statement))
                {
                    continue;
                }

                evaluator.Use = (block.Id, index);
                evaluator.Statement = statement;
                if ((TryBlockCopy(statement, evaluator, resolver) ?? LocalCopy(statement, resolver)) is { } assignment)
                {
                    statements = statements.SetItem(index, assignment);
                }
            }

            if (statements != block.Statements)
            {
                (rewritten ??= [])[block.Id] = block with { Statements = statements };
            }
        }

        return rewritten is null ? method : WithBlocks(method, method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block)));

        static bool IsBlockCopy(SemanticStatement statement) =>
            statement is SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy" or "call.memmove", Arguments.Length: 3 } };

        // 两头都是值类型局部（TryBlockCopy 把这种留给值类型拷贝折叠；末尾没有后续了）。
        static SemanticStatement? LocalCopy(SemanticStatement statement, AccessPathResolver resolver) =>
            statement is SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Arguments:
                    [
                        SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var targetType } } target,
                        SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var sourceType } } source,
                        var length
                    ]
                } copy
            }
            && AccessPathFacts.TryInteger(length, out var size)
            && AccessPathFacts.SameType(targetType, sourceType)
            && resolver.ValueSize(targetType) == size
                ? new SemanticStatement.Assign(target, source, copy.Evidence)
                : null;
    }

    /// <summary>
    /// <c>il2cpp_codegen_memcpy(目的, 源, n)</c> 整颗搬一个值类型：两头各是值类型局部本身（实参就是它的存储），
    /// 或按访问路径恰落在某个槽（数组元素 / 字段）的起点；两头类型相同、体积正好是 n，就是一次赋值 <c>目的 = 源</c>。
    /// 两头都是局部的归值类型拷贝折叠管。地址怎么算出来的（强度削减的偏移、换元后的下标）都不看，只看求值后的线性形。
    /// </summary>
    private static SemanticStatement? TryBlockCopy(SemanticStatement statement, AddressEvaluator evaluator, AccessPathResolver resolver)
    {
        if (statement is not SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.memcpy" or "call.memmove",
                    Arguments: [var target, var source, var length]
                } copy
            }
            || !AccessPathFacts.TryInteger(length, out var size) || size is <= 0 or > int.MaxValue
            || (target is SemanticExpression.Local && source is SemanticExpression.Local)
            || Slot(target) is not { Type: TypeConstraint.ManagedValue { Type: var targetType } } to
            || Slot(source) is not { Type: TypeConstraint.ManagedValue { Type: var sourceType } } from
            || !AccessPathFacts.SameType(targetType, sourceType)
            || resolver.ValueSize(targetType) != size)
        {
            return null;
        }

        return new SemanticStatement.Assign(to, from, copy.Evidence);

        SemanticExpression? Slot(SemanticExpression argument)
        {
            // memcpy 的实参是地址；值类型的左值（局部、字段、元素）出现在这个位置上只能是它的存储的地址——一颗结构体的值当不了地址。
            // 以前只认局部：`memcpy(local, request.field, n)`（源已经解成按地址传入的结构体形参里的值类型字段）留成残留。
            if (argument is SemanticExpression.Local { Type: TypeConstraint.ManagedValue }
                or SemanticExpression.Field { Type: TypeConstraint.ManagedValue }
                or SemanticExpression.ArrayElement { Type: TypeConstraint.ManagedValue })
            {
                return argument;
            }

            // 种类未知、宽度给满 n：值类型起点上解析器按整颗解（见 AccessPathResolver.AccessBytes）。
            return evaluator.Evaluate(argument, out _) is { Base: not null } address
                ? ResolveSized(resolver, address, new TypeConstraint.Unknown(copy.Evidence), copy.Evidence, (int)size)
                : null;
        }
    }
}
