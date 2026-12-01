using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// clang 把几个 <c>x is D</c> 分支的尾巴并成一块：<c>TelepathyTransport.port</c> 和 <c>KcpTransport.Port</c> 恰好在同一个位移，
/// 两条路都跳进同一条 <c>ldrh w0, [x0, #112]</c>。基址的静态类型（Transport）上没有这个字段，单看这一句解不出来；
/// 每条入边的条件却已经证明了那条路上的类型。把这块按入边拆开，访存各按自己那条路的类型解成字段，写出来就是源码的两个分支。
/// 只认：块小、所有入边都是对同一个值的类型测试、每个类型在这个位移上都有宽度相符的字段。
/// </summary>
public static class TypeTestedTailSplitting
{
    private const int MaximumStatements = 6;

    public static SemanticMethod Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return method;
        }

        var context = method.Method.DeclaringType;
        var predecessors = new Dictionary<int, List<SemanticBlock>>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block).Distinct())
            {
                if (!predecessors.TryGetValue(successor, out var list))
                {
                    predecessors[successor] = list = [];
                }

                list.Add(block);
            }
        }

        var exceptionTargets = method.Blocks.SelectMany(block => block.ExceptionSuccessors).ToHashSet();
        var nextId = method.Blocks.Max(block => block.Id) + 1;
        var rewritten = new Dictionary<int, SemanticBlock>();
        var added = new List<SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (block.Id == method.EntryBlockId
                || block.Statements.Length > MaximumStatements
                || exceptionTargets.Contains(block.Id)
                || !predecessors.TryGetValue(block.Id, out var incoming)
                || incoming.Count < 1
                || block.Statements.Select(AccessBasis).FirstOrDefault(found => found is not null) is not { } basis)
            {
                continue;
            }

            var tested = incoming.Select(predecessor => TestedType(predecessor, block.Id, basis)).ToList();
            if (tested.Any(type => type is null))
            {
                continue;
            }

            var copies = tested.Select(type => Specialize(block, basis, type!.Value, lookup, context)).ToList();
            if (copies.Any(copy => copy is null))
            {
                continue;
            }

            for (var index = 0; index < incoming.Count; index++)
            {
                var predecessor = rewritten.GetValueOrDefault(incoming[index].Id, incoming[index]);
                var branch = (SemanticStatement.ConditionalBranch)predecessor.Statements[^1];
                var id = index == 0 ? block.Id : nextId++;
                if (index == 0)
                {
                    rewritten[block.Id] = block with { Statements = copies[index]!.Value };
                    continue;
                }

                added.Add(new SemanticBlock(id, copies[index]!.Value, block.ExceptionSuccessors));
                rewritten[predecessor.Id] = predecessor with
                {
                    Statements = predecessor.Statements.SetItem(
                        predecessor.Statements.Length - 1,
                        branch with
                        {
                            TrueBlock = branch.TrueBlock == block.Id ? id : branch.TrueBlock,
                            FalseBlock = branch.FalseBlock == block.Id ? id : branch.FalseBlock
                        })
                };
            }
        }

        if (rewritten.Count == 0)
        {
            return method;
        }

        var blocks = method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block)).Concat(added);
        return AccessPathFolding.WithBlocks(method, blocks);
    }

    /// <summary>语句里第一处还没解成字段的访存的基址（静态类型是某个类）。</summary>
    private static SemanticExpression? AccessBasis(SemanticStatement statement)
    {
        if (statement is SemanticStatement.StoreIntrinsic
            {
                Name: "store.unknown",
                Arguments: [_, { Type: TypeConstraint.ManagedReference { Type: not null } } target, var at]
            }
            && SemanticConstants.TryInt64(at, out _))
        {
            return target;
        }

        return SemanticExpressionWalk.Roots(statement)
            .SelectMany(SemanticExpressionWalk.All)
            .Select(expression => TryManagedLoadBaseOffset(expression, out var basis, out _) ? basis : null)
            .FirstOrDefault(basis => basis is not null);
    }

    private static bool TryManagedLoadBaseOffset(
        SemanticExpression expression,
        out SemanticExpression basis,
        out long offset)
    {
        basis = null!;
        offset = 0;
        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load)
        {
            return false;
        }

        if (load.Arguments is [{ Type: TypeConstraint.ManagedReference { Type: not null } } direct, var offExpr]
            && SemanticConstants.TryInt64(offExpr, out var directOff))
        {
            basis = direct;
            offset = directOff;
            return true;
        }

        if (load.Arguments is [var addr])
        {
            SemanticExpression? l = null;
            SemanticExpression? r = null;
            if (addr is SemanticExpression.Binary { Operator: "+", Left: var bl, Right: var br })
            {
                l = bl;
                r = br;
            }
            else if (addr is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var pl, var pr] })
            {
                l = pl;
                r = pr;
            }

            if (l is not null && r is not null)
            {
                if (l.Type is TypeConstraint.ManagedReference { Type: not null } && SemanticConstants.TryInt64(r, out var rOff))
                {
                    basis = l;
                    offset = rOff;
                    return true;
                }

                if (r.Type is TypeConstraint.ManagedReference { Type: not null } && SemanticConstants.TryInt64(l, out var lOff))
                {
                    basis = r;
                    offset = lOff;
                    return true;
                }
            }
        }

        return false;
    }

    /// <summary>
    /// 这条边上类型测试证明的类型：
    /// <list type="bullet">
    /// <item><c>(x as D) != null</c> 为真进来，或 <c>== null</c> 为假进来；</item>
    /// <item><c>x.GetType() == typeof(D)</c>（或 <c>metadata.type:D</c>）为真进来，或 <c>!=</c> 为假进来。</item>
    /// </list>
    /// </summary>
    private static TypeKey? TestedType(SemanticBlock predecessor, int target, SemanticExpression basis)
    {
        if (predecessor.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch
            {
                Condition: SemanticExpression.Binary { Operator: var comparison and ("!=" or "=="), Left: var left, Right: var right }
            } branch
            || branch.TrueBlock == branch.FalseBlock)
        {
            return null;
        }

        if (left is SemanticExpression.Unary { Operator: "as", Operand: var value, Type: TypeConstraint.ManagedReference { Type: { } asType } }
            && right is SemanticExpression.Constant { Value: null or 0 or 0L or 0UL }
            && (comparison == "!=" ? branch.TrueBlock : branch.FalseBlock) == target
            && SemanticDefinitions.StructurallyEqual(value, basis))
        {
            return asType;
        }

        if (TryExactTypeComparison(left, right, basis, out var exactType)
            || TryExactTypeComparison(right, left, basis, out exactType))
        {
            if ((comparison == "==" ? branch.TrueBlock : branch.FalseBlock) == target)
            {
                return exactType;
            }
        }

        return null;
    }

    private static bool TryExactTypeComparison(
        SemanticExpression getTypeSide,
        SemanticExpression tokenSide,
        SemanticExpression basis,
        out TypeKey exactType)
    {
        exactType = default;
        if (getTypeSide is not SemanticExpression.Call
            {
                Receiver: { } receiver,
                Arguments.Length: 0
            } call
            || !(string.Equals(call.Method?.Name, "GetType", StringComparison.Ordinal)
                || string.Equals(call.DisplayName, "GetType", StringComparison.Ordinal))
            || !SemanticDefinitions.StructurallyEqual(receiver, basis))
        {
            return false;
        }

        if (tokenSide is SemanticExpression.RuntimeIntrinsic { Name: var name }
            && FactDbVirtualDispatchResolver.TryParseTypeUsageName(name, out var assembly, out var fullName)
            && FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName) is { } parsedType)
        {
            exactType = parsedType;
            return true;
        }

        if (tokenSide is SemanticExpression.RuntimeIntrinsic
            {
                Name: var fallbackName,
                Type: TypeConstraint.ManagedReference { Type: { } tokenType }
            }
            && fallbackName.StartsWith("metadata.type", StringComparison.Ordinal))
        {
            exactType = tokenType;
            return true;
        }

        return false;
    }

    /// <summary>这块在已知基址是 <paramref name="type"/> 时的样子；有访存解不成那个类型的字段就是 null。</summary>
    private static ImmutableArray<SemanticStatement>? Specialize(
        SemanticBlock block,
        SemanticExpression basis,
        TypeKey type,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var failed = false;
        var receiver = new SemanticExpression.Unary("cast", basis, new TypeConstraint.ManagedReference(type, basis.Evidence), basis.Evidence);
        SemanticExpression.Field? FieldAt(long offset, int width)
        {
            if (lookup.FindInstanceField(type, offset, context) is { } field
                && (width <= 0
                    || FrameSlotPromotion.Width(field.Type) == width
                    || field.Type is TypeConstraint.ManagedValue { Type: var mv } && lookup.UnboxedInstanceSize(mv, context) == width))
            {
                return new SemanticExpression.Field(field.Key, receiver, false, field.Type, basis.Evidence);
            }

            failed = true;
            return null;
        }

        var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: [var value, var target, var at] } store
                && SemanticDefinitions.StructurallyEqual(target, basis)
                && SemanticConstants.TryInt64(at, out var stored))
            {
                if (FieldAt(stored, store.AccessWidth) is { } written)
                {
                    statements.Add(new SemanticStatement.Assign(written, value, store.Evidence));
                }

                continue;
            }

            statements.Add(SemanticExpressionRewrite.Statement(statement, expression =>
                expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
                && TryManagedLoadBaseOffset(load, out var from, out var read)
                && SemanticDefinitions.StructurallyEqual(from, basis)
                    ? (SemanticExpression?)FieldAt(read, load.AccessWidth) ?? expression
                    : expression));
        }

        return failed ? null : statements.ToImmutable();
    }
}
