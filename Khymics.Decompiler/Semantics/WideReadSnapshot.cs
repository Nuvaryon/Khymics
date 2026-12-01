using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record WideReadSnapshotResult(SemanticMethod Method, int Split);

/// <summary>
/// 一次宽读（<c>ldr q</c> / <c>ldur q</c> / <c>ldr d</c>）从值类型局部 S 读出几个相邻的 float 字段装进一颗寄存器，S 随后又被改写
/// （整颗赋值、写字段、交给调用）：那颗寄存器的每条 lane 是 S 在读的那一刻的字段。命名时宽读只写成首字段（<c>X = S.m10</c>），
/// 后面的 lane 再按「下一个字段」在使用点重读 S，读到的就成了改写之后的值。
/// g2 Car.GetWorldInverseInertia：identity 拷进帧上一块，错位的 <c>ldur q</c> 把非对角元存档，随后那块当 Internal_Transpose 的 sret，
/// 非对角元成了转置结果的字段（<b>错码</b>）。
/// 在读的那一刻按 lane 拍下快照（<c>X_k = load(S, off + 4k)</c>），X 拼成这几条 lane（<c>insert.compound_part</c> 链），
/// 之后按 lane 取的都是快照。只拆每条 lane 都恰是 S 的一个 float 字段、X 只被按 lane 取或整颗写出去的那种。
/// S 在读之后没有可能的改写时照样按 lane 拼，只是不用临时量：首字段那个名字丢了读宽，X 整颗溢出到栈上、再按 lane 从栈上读回时
/// 后几条 lane 无处可接（同一个 Car.GetWorldInverseInertia：S 的后一次整颗赋值被值类型局部的寿命拆分分给了别的变量之后，
/// 新矩阵的 m30、m01、m02、m12 四次写整个丢了）。
/// </summary>
public static class WideReadSnapshot
{
    public static WideReadSnapshotResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new WideReadSnapshotResult(method, 0);
        }

        var writes = WritePositions(method);
        var successors = method.Blocks.ToDictionary(
            block => block.Id,
            block => SemanticReachability.Successors(block).ToArray());
        var laneUsed = LaneOnlyLocals(method);
        var nextId = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var rewritten = new Dictionary<int, SemanticBlock>();
        var split = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                    && laneUsed.Contains(target.Id)
                    && TryWideRead(value, lookup, out var source, out var offset, out var lanes, out var laneBytes))
                {
                    var pinned = MutatedAfter(writes, successors, source.Id, block.Id, index);
                    statements.AddRange(Snapshot(target, source, offset, lanes, laneBytes, (SemanticExpression.RuntimeIntrinsic)value, pinned, ref nextId));
                    changed = true;
                    split++;
                    continue;
                }

                if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                    && StoredValueCount(store) is var count and > 0)
                {
                    var arguments = store.Arguments.ToBuilder();
                    var hoisted = false;
                    for (var argument = 0; argument < count; argument++)
                    {
                        if (TryWideRead(store.Arguments[argument], lookup, out var read, out var readOffset, out var readLanes, out var readLaneBytes))
                        {
                            var holder = new SemanticExpression.Local(
                                nextId++,
                                null,
                                store.Arguments[argument].Type,
                                store.Arguments[argument].Evidence);
                            var pinnedRead = MutatedAfter(writes, successors, read.Id, block.Id, index);
                            statements.AddRange(Snapshot(holder, read, readOffset, readLanes, readLaneBytes, (SemanticExpression.RuntimeIntrinsic)store.Arguments[argument], pinnedRead, ref nextId));
                            arguments[argument] = holder;
                            hoisted = true;
                            split++;
                        }
                    }

                    if (hoisted)
                    {
                        statements.Add(store with { Arguments = arguments.ToImmutable() });
                        changed = true;
                        continue;
                    }
                }

                statements.Add(statement);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return split == 0
            ? new WideReadSnapshotResult(method, 0)
            : new WideReadSnapshotResult(SemanticReachability.KeepReachable(method, rewritten), split);
    }

    /// <summary>
    /// <c>load.compound / load.unknown(S, off)</c>，读宽 8 或 16，S 是值类型局部，按 4 字节恰好全为 float 字段、
    /// 或读宽 16 且按 8 字节恰好全为 double 字段的起点。
    /// </summary>
    private static bool TryWideRead(
        SemanticExpression expression,
        IInstanceFieldLookup lookup,
        out SemanticExpression.Local source,
        out long offset,
        out int lanes,
        out int laneBytes)
    {
        source = null!;
        offset = 0;
        lanes = 0;
        laneBytes = 0;
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound" or "load.unknown",
                AccessWidth: var width,
                Arguments: [SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var owner } } local, .. var rest]
            }
            || width is not (8 or 16)
            || rest.Length > 1
            || rest.Length == 1 && !SemanticConstants.TryInt64(rest[0], out offset))
        {
            return false;
        }

        if (MatchesHomogeneousFloatLanes(lookup, owner, offset, width, 4))
        {
            source = local;
            lanes = width / 4;
            laneBytes = 4;
            return true;
        }

        if (width == 16 && MatchesHomogeneousFloatLanes(lookup, owner, offset, width, 8))
        {
            source = local;
            lanes = 2;
            laneBytes = 8;
            return true;
        }

        return false;
    }

    private static bool MatchesHomogeneousFloatLanes(
        IInstanceFieldLookup lookup,
        TypeKey owner,
        long offset,
        int width,
        int laneBytes)
    {
        var expectedBits = laneBytes * 8;
        FieldKey? previous = offset >= laneBytes ? lookup.FindInstanceField(owner, offset - laneBytes, owner)?.Key : null;
        for (var lane = 0; lane < width / laneBytes; lane++)
        {
            if (lookup.FindInstanceField(owner, offset + lane * laneBytes, owner) is not { Type: TypeConstraint.Float { Width: var bits } } field
                || bits != expectedBits
                || previous is { } before && before == field.Key)
            {
                return false;
            }

            previous = field.Key;
        }

        return true;
    }

    /// <summary>
    /// 按 lane 拼回宽读：每条 lane 是 S 在那个位移上的 4 / 8 字节读。<paramref name="pinned"/>（S 之后可能被改写）时每条 lane 先落进一颗临时量，
    /// 否则直接拼读本身——拆不拆只看读宽：宽读是几条 lane，不是首字段。
    /// </summary>
    private static IEnumerable<SemanticStatement> Snapshot(
        SemanticExpression.Local holder,
        SemanticExpression.Local source,
        long offset,
        int lanes,
        int laneBytes,
        SemanticExpression.RuntimeIntrinsic read,
        bool pinned,
        ref int nextId)
    {
        var evidence = read.Evidence;
        var snapshots = new List<SemanticStatement>(lanes + 1);
        var laneType = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        SemanticExpression packed = new SemanticExpression.Constant(0L, holder.Type, evidence);
        for (var lane = 0; lane < lanes; lane++)
        {
            SemanticExpression taken = new SemanticExpression.RuntimeIntrinsic(
                "load.unknown",
                [source, new SemanticExpression.Constant(offset + lane * laneBytes, new TypeConstraint.Integer(64, Signedness.Unknown, evidence), evidence)],
                new TypeConstraint.Unknown(evidence),
                evidence)
            {
                AccessWidth = laneBytes
            };
            if (pinned)
            {
                var snapshot = new SemanticExpression.Local(nextId++, null, new TypeConstraint.Unknown(evidence), evidence);
                snapshots.Add(new SemanticStatement.Assign(snapshot, taken, evidence));
                taken = snapshot;
            }

            packed = new SemanticExpression.RuntimeIntrinsic(
                "insert.compound_part",
                [packed, new SemanticExpression.Constant((long)lane, laneType, evidence), taken],
                holder.Type,
                evidence)
            {
                AccessWidth = laneBytes == 8 ? 8 : 0
            };
        }

        snapshots.Add(new SemanticStatement.Assign(holder, packed, evidence));
        return snapshots;
    }

    /// <summary>写进值类型局部的位置（块、语句序号）：整颗赋值、写它的字段、经它的地址写、把它交给调用。</summary>
    private static Dictionary<int, List<(int Block, int Index)>> WritePositions(SemanticMethod method)
    {
        var writes = new Dictionary<int, List<(int Block, int Index)>>();
        void Add(int local, int block, int index)
        {
            if (!writes.TryGetValue(local, out var list))
            {
                list = [];
                writes[local] = list;
            }

            list.Add((block, index));
        }

        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.Assign { Target: var target })
                {
                    var root = target;
                    while (root is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver })
                    {
                        root = receiver;
                    }

                    if (root is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } written)
                    {
                        Add(written.Id, block.Id, index);
                    }
                }

                if (statement is SemanticStatement.StoreIntrinsic store
                    && StoredValueCount(store) is var count and > 0
                    && count < store.Arguments.Length
                    && store.Arguments[count] is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } based)
                {
                    Add(based.Id, block.Id, index);
                }

                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    var passed = node switch
                    {
                        SemanticExpression.Call call => call.Arguments.Append(call.Receiver),
                        SemanticExpression.RuntimeIntrinsic { Name: var name } intrinsic when name.StartsWith("call.", StringComparison.Ordinal) => intrinsic.Arguments,
                        _ => []
                    };
                    foreach (var argument in passed)
                    {
                        if (argument is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } handed)
                        {
                            Add(handed.Id, block.Id, index);
                        }
                    }
                }
            }
        }

        return writes;
    }

    /// <summary>从 (块, 序号) 之后（同块后面的语句，或沿后继走得到的块）有没有可能写到这颗局部。</summary>
    private static bool MutatedAfter(
        Dictionary<int, List<(int Block, int Index)>> writes,
        Dictionary<int, int[]> successors,
        int local,
        int block,
        int index)
    {
        if (!writes.TryGetValue(local, out var positions))
        {
            return false;
        }

        if (positions.Any(position => position.Block == block && position.Index > index))
        {
            return true;
        }

        var reached = new HashSet<int>();
        var pending = new Stack<int>(successors.TryGetValue(block, out var next) ? next : []);
        while (pending.Count > 0)
        {
            var current = pending.Pop();
            if (!reached.Add(current))
            {
                continue;
            }

            if (positions.Any(position => position.Block == current))
            {
                return true;
            }

            foreach (var successor in successors.TryGetValue(current, out var more) ? more : [])
            {
                pending.Push(successor);
            }
        }

        return false;
    }

    /// <summary>只被按 lane 取（<c>load.compound_part(X, k)</c>）或整颗当写入值写出去的局部；当标量用的不拆（那是首 lane 的约定）。</summary>
    private static HashSet<int> LaneOnlyLocals(SemanticMethod method)
    {
        var good = new HashSet<int>();
        var bad = new HashSet<int>();
        void Visit(SemanticExpression expression)
        {
            switch (expression)
            {
                case SemanticExpression.Local local:
                    bad.Add(local.Id);
                    return;
                case SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [SemanticExpression.Local part, .. var tail] }:
                    good.Add(part.Id);
                    foreach (var item in tail)
                    {
                        Visit(item);
                    }

                    return;
            }

            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                Visit(child);
            }
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: var target, Value: var value }:
                    if (target is not SemanticExpression.Local)
                    {
                        Visit(target);
                    }

                    Visit(value);
                    break;
                case SemanticStatement.StoreIntrinsic store when StoredValueCount(store) is var count and > 0:
                    for (var index = 0; index < store.Arguments.Length; index++)
                    {
                        if (index < count && store.Arguments[index] is SemanticExpression.Local stored)
                        {
                            good.Add(stored.Id);
                            continue;
                        }

                        Visit(store.Arguments[index]);
                    }

                    break;
                default:
                    foreach (var node in SemanticExpressionWalk.Roots(statement))
                    {
                        Visit(node);
                    }

                    break;
            }
        }

        good.ExceptWith(bad);
        return good;
    }

    /// <summary>写入值的个数：地址（和末尾的常数位移）之前那几个。</summary>
    private static int StoredValueCount(SemanticStatement.StoreIntrinsic store)
    {
        var addressCount = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _) ? 2 : 1;
        return store.Arguments.Length - addressCount;
    }
}
