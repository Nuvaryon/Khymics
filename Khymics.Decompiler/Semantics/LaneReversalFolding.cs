using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// <c>rev64 vd.2s, vn.2s</c>（<c>.4s</c> 同）在每个 64 位半边里对调 32 位 lane：读结果的第 k 条就是读源的第 k^1 条。
/// clang 把 <c>a.p = b.q; a.q = b.p</c> 并成 <c>ldr d0; rev64; str d0</c>（blockdefenders BrickModel.SaveGameData：两个相邻 int 字段对调着存），
/// 把 <c>new Vector2(v.y, v.x)</c> 放进逐 lane 运算（RogueExp 的贝塞尔控制点）都是这个形状。不按 lane 对调，整颗 rev64 留成残留，
/// 第二条 lane 还会被读成第一条。
/// 读 lane 的那一刻源可能已经被改写，所以只看单赋值的结果和单赋值的源；源是一次比字段宽的读时，第 k 条就是那次读的第 k 个相邻字段，在读的位置拍下来。
/// </summary>
internal static class LaneReversalFolding
{
    private const int LaneBytes = 4;

    public static SemanticMethod Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var reversals = definitions
            .Where(pair => pair.Value is SemanticExpression.RuntimeIntrinsic { Name: "arm64.rev64", Arguments: [SemanticExpression.Local source, ..] }
                && definitions.ContainsKey(source.Id))
            .ToDictionary(pair => pair.Key, pair => (SemanticExpression.Local)((SemanticExpression.RuntimeIntrinsic)pair.Value).Arguments[0]);
        if (reversals.Count == 0)
        {
            return method;
        }

        var nextId = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var snapshots = new Dictionary<(int Source, int Lane), SemanticExpression.Local>();
        var inserted = new Dictionary<int, List<SemanticStatement>>();
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var changed = false;
            var statements = block.Statements.Select(statement =>
            {
                var next = SemanticExpressionMap.Map(statement, node =>
                    node is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.compound_part",
                        Arguments: [SemanticExpression.Local reversed, SemanticExpression.Constant { } index]
                    } lane
                    && reversals.TryGetValue(reversed.Id, out var source)
                    && SemanticConstants.TryInt64(index, out var at)
                        ? Lane(source, (int)at ^ 1, lane, definitions, lookup, snapshots, inserted, ref nextId)
                        : node);
                changed |= !ReferenceEquals(next, statement);
                return next;
            }).ToImmutableArray();
            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements, block.ExceptionSuccessors);
            }
        }

        if (rewritten.Count == 0)
        {
            return method;
        }

        var reads = new HashSet<int>();
        foreach (var statement in method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block)).SelectMany(block => block.Statements))
        {
            var value = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign ? assign.Value : null;
            foreach (var node in value is null ? SemanticExpressionWalk.All(statement) : SemanticExpressionWalk.All(value))
            {
                if (node is SemanticExpression.Local read)
                {
                    reads.Add(read.Id);
                }
            }
        }

        foreach (var block in method.Blocks)
        {
            var current = rewritten.GetValueOrDefault(block.Id, block);
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(current.Statements.Length);
            foreach (var statement in current.Statements)
            {
                // 对调的结果都按 lane 读走了：这句没用了。
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } && reversals.ContainsKey(target.Id) && !reads.Contains(target.Id))
                {
                    continue;
                }

                builder.Add(statement);
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local defined } && inserted.TryGetValue(defined.Id, out var after))
                {
                    builder.AddRange(after);
                }
            }

            rewritten[block.Id] = new SemanticBlock(block.Id, builder.ToImmutable(), block.ExceptionSuccessors);
        }

        return SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticExpression Lane(
        SemanticExpression.Local source,
        int lane,
        SemanticExpression.RuntimeIntrinsic original,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        Dictionary<(int Source, int Lane), SemanticExpression.Local> snapshots,
        Dictionary<int, List<SemanticStatement>> inserted,
        ref int nextId)
    {
        var plain = original with
        {
            Arguments = [source, new SemanticExpression.Constant((long)lane, original.Arguments[1].Type, original.Evidence)]
        };
        if (definitions.GetValueOrDefault(source.Id) is not SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field
            || WideAccessEvidence.Read(field.Evidence) is not { } read
            || LaneBytes * lane >= read.Width
            || field.Type is not (TypeConstraint.Integer { Width: 32 } or TypeConstraint.Float { Width: 32 }))
        {
            return plain;
        }

        if (lane == 0)
        {
            return source;
        }

        if (snapshots.TryGetValue((source.Id, lane), out var known))
        {
            return known;
        }

        var owner = receiver.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } reference } => reference,
            TypeConstraint.ManagedValue { Type: var value } => value,
            _ => field.Key.DeclaringType
        };
        if (lookup?.FindInstanceField(owner, read.Offset + (long)LaneBytes * lane, field.Key.DeclaringType)
            is not { Type: TypeConstraint.Integer { Width: 32 } or TypeConstraint.Float { Width: 32 } } member)
        {
            return plain;
        }

        var snapshot = new SemanticExpression.Local(nextId++, null, member.Type, original.Evidence);
        snapshots[(source.Id, lane)] = snapshot;
        if (!inserted.TryGetValue(source.Id, out var after))
        {
            inserted[source.Id] = after = [];
        }

        after.Add(new SemanticStatement.Assign(
            snapshot,
            new SemanticExpression.Field(member.Key, receiver, false, member.Type, original.Evidence),
            original.Evidence));
        return snapshot;
    }
}
