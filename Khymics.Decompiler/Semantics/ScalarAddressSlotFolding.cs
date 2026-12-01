using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record ScalarAddressSlotFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 标量局部被当成值类型栈槽的地址：<c>store.compound(m.m00, f, 0)</c> /
/// <c>load.compound(f, 0)</c>。SSA 把溅出槽和旁边的 float 并到同一号，
/// 源码是一颗 <c>Matrix4x4</c> / HFA 局部，不是对 fresnel 做访存。
///
/// 两种认法，都不绑脚本名：
/// 1. 写进去的值是某颗值类型的 0 号字段、位移 0（大结构体同址）。
///    clang 常先 <c>fcvt</c> 再存，要剥 <c>float_convert</c> 才认得出字段。
/// 2. 同一号既是 <c>store.compound(float, f, 0)</c> 的目的，又是
///    <c>load.compound(f, 0)</c> 的基址——AAPCS64 把 2×f32 HFA 溅到
///    一个标量 SSA 上（<c>new Vector2(scale, 0)</c> / GUI 量尺）。
/// 整颗新建 / 2 元 HFA 经 0 号字段溅出时改写成 <c>slot = value</c>。
/// 原来的标量赋值不动。与 Unity / metadata 版本无关。
/// </summary>
public static class ScalarAddressSlotFolding
{
    private static readonly TypeKey WellKnownVector2 =
        new("UnityEngine.CoreModule.dll", "UnityEngine", "Vector2");

    public static ScalarAddressSlotFoldingResult Apply(
        SemanticMethod method,
        IValueTypePartLookup? parts)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (parts is null)
        {
            return new ScalarAddressSlotFoldingResult(method, 0);
        }

        var context = method.Method.DeclaringType;
        var slots = InferSlots(method, parts, context);
        if (slots.Count == 0)
        {
            return RewriteUnboundFirstFieldLoads(method, parts, context);
        }

        var nextId = NextLocalId(method);
        var replacements = new Dictionary<int, SemanticExpression.Local>();
        foreach (var (id, type) in slots)
        {
            replacements[id] = new SemanticExpression.Local(
                nextId++,
                null,
                new TypeConstraint.ManagedValue(type, EvidenceSet.Empty),
                EvidenceSet.Empty);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var mapped = RewriteStatement(statement, replacements, parts, context, ref folded);
                changed |= !ReferenceEquals(mapped, statement);
                statements.Add(mapped);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        var slotted = rewritten.Count == 0
            ? new ScalarAddressSlotFoldingResult(method, 0)
            : new ScalarAddressSlotFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
        var lost = RewriteUnboundFirstFieldLoads(slotted.Method, parts, context);
        return lost.Folded == 0
            ? slotted
            : new ScalarAddressSlotFoldingResult(lost.Method, slotted.Folded + lost.Folded);
    }

    /// <summary>
    /// 标量 SSA 当值类型槽地址，但写端已被收掉，只剩
    /// <c>load.compound(未定义 float, 0)</c>。AAPCS64 上这就是 0 号字段。
    /// 方法里若只有一颗值类型被读过至少两个字段，0 号字段按布局取，
    /// 不猜名字。只改算术 / 调用里的数值用法，<c>FromPointer(float)</c> 不动。
    /// </summary>
    private static ScalarAddressSlotFoldingResult RewriteUnboundFirstFieldLoads(
        SemanticMethod method,
        IValueTypePartLookup parts,
        TypeKey context)
    {
        if (!TryUniqueFirstFieldRead(method, parts, context, out var field))
        {
            return new ScalarAddressSlotFoldingResult(method, 0);
        }

        var defined = AssignedLocals(method);
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var mapped = RewriteNumericUses(statement, expression =>
                {
                    if (!IsUnboundScalarCompoundLoad(expression, defined))
                    {
                        return expression;
                    }

                    folded++;
                    return field with { Evidence = expression.Evidence.Union(field.Evidence) };
                });
                changed |= !ReferenceEquals(mapped, statement);
                statements.Add(mapped);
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
            ? new ScalarAddressSlotFoldingResult(method, 0)
            : new ScalarAddressSlotFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static HashSet<int> AssignedLocals(SemanticMethod method)
    {
        var defined = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                })
            {
                defined.Add(local.Id);
            }
        }

        return defined;
    }

    private static bool TryUniqueFirstFieldRead(
        SemanticMethod method,
        IValueTypePartLookup parts,
        TypeKey context,
        out SemanticExpression.Field field)
    {
        field = null!;
        var aliases = ValueLocalAliases(method);
        var reads = new Dictionary<string, (SemanticExpression Receiver, HashSet<string> Names)>(
            StringComparer.Ordinal);
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(ValueExpressions))
        {
            if (expression is not SemanticExpression.Field
                {
                    Receiver: { Type: TypeConstraint.ManagedValue } receiver
                } read
                || !TryReceiverIdentity(receiver, aliases, out var found))
            {
                continue;
            }

            if (!reads.TryGetValue(found, out var seen))
            {
                seen = (receiver, new HashSet<string>(StringComparer.Ordinal));
                reads[found] = seen;
            }

            seen.Names.Add(read.Key.Name);
        }

        SemanticExpression.Field? unique = null;
        foreach (var (_, seen) in reads)
        {
            if (seen.Names.Count < 2
                || seen.Receiver.Type is not TypeConstraint.ManagedValue { Type: { } owner }
                || parts.FindInstanceFieldByLayoutIndex(owner, 0, context) is not { } first
                || first.Type is not TypeConstraint.Float)
            {
                continue;
            }

            var candidate = new SemanticExpression.Field(
                first.Key,
                seen.Receiver,
                false,
                first.Type,
                seen.Receiver.Evidence);
            if (unique is not null)
            {
                return false;
            }

            unique = candidate;
        }

        field = unique!;
        return unique is not null;
    }

    /// <summary>
    /// <c>a = b</c> 的两颗 ManagedValue 是同一槽的拷贝。0 号字段读算成同一个证人。
    /// </summary>
    private static Dictionary<int, int> ValueLocalAliases(SemanticMethod method)
    {
        var parent = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local
                    {
                        Type: TypeConstraint.ManagedValue,
                        Id: var dest
                    },
                    Value: SemanticExpression.Local
                    {
                        Type: TypeConstraint.ManagedValue,
                        Id: var source
                    }
                })
            {
                continue;
            }

            parent.TryAdd(dest, dest);
            parent.TryAdd(source, source);
            parent[FindAlias(parent, dest)] = FindAlias(parent, source);
        }

        return parent;
    }

    private static int FindAlias(Dictionary<int, int> parent, int id)
    {
        if (!parent.TryGetValue(id, out var next) || next == id)
        {
            return id;
        }

        return parent[id] = FindAlias(parent, next);
    }

    private static IEnumerable<SemanticExpression> ValueExpressions(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign assign => SemanticExpressionWalk.All(assign.Value),
            SemanticStatement.Return { Value: { } returned } => SemanticExpressionWalk.All(returned),
            SemanticStatement.Expression expression => SemanticExpressionWalk.All(expression.Value),
            SemanticStatement.StoreIntrinsic store when store.Arguments.Length > 0 =>
                SemanticExpressionWalk.All(store.Arguments[0]),
            _ => []
        };

    private static bool TryReceiverIdentity(
        SemanticExpression? receiver,
        Dictionary<int, int> aliases,
        out string identity)
    {
        identity = "";
        switch (receiver)
        {
            case SemanticExpression.Local local:
                identity = "L" + FindAlias(aliases, local.Id);
                return true;
            case SemanticExpression.Parameter parameter:
                identity = "P" + parameter.Index;
                return true;
            default:
                return false;
        }
    }

    private static bool IsUnboundScalarCompoundLoad(
        SemanticExpression expression,
        IReadOnlySet<int> defined) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "load.unknown" or "load.compound",
            Arguments: [SemanticExpression.Local basis, ..] arguments
        }
        && IsScalarAddressType(basis.Type)
        && !defined.Contains(basis.Id)
        && expression.Type is TypeConstraint.Float or TypeConstraint.Integer or TypeConstraint.Unknown
        && (arguments.Length < 2 || SemanticConstants.TryInt64(arguments[1], out var offset) && offset == 0);

    private static SemanticStatement RewriteNumericUses(
        SemanticStatement statement,
        Func<SemanticExpression, SemanticExpression> fold)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                return assign with { Value = RewriteNumericUses(assign.Value, fold) };
            case SemanticStatement.Return { Value: { } returned } ret:
                return ret with { Value = RewriteNumericUses(returned, fold) };
            case SemanticStatement.Expression expression:
                return expression with { Value = RewriteNumericUses(expression.Value, fold) };
            default:
                return statement;
        }
    }

    private static SemanticExpression RewriteNumericUses(
        SemanticExpression expression,
        Func<SemanticExpression, SemanticExpression> fold)
    {
        switch (expression)
        {
            case SemanticExpression.Binary binary:
                return binary with
                {
                    Left = fold(RewriteNumericUses(binary.Left, fold)),
                    Right = fold(RewriteNumericUses(binary.Right, fold))
                };
            case SemanticExpression.Unary unary:
                return unary with { Operand = fold(RewriteNumericUses(unary.Operand, fold)) };
            case SemanticExpression.Call call:
                return call with
                {
                    Receiver = call.Receiver is { } receiver
                        ? fold(RewriteNumericUses(receiver, fold))
                        : null,
                    Arguments =
                    [
                        .. call.Arguments.Select(argument => fold(RewriteNumericUses(argument, fold)))
                    ]
                };
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "FromPointer" or "ToPointer" or "ptr.from" or "ptr.to"
            }:
                return expression;
            default:
                return fold(expression);
        }
    }

    private static Dictionary<int, TypeKey> InferSlots(
        SemanticMethod method,
        IValueTypePartLookup parts,
        TypeKey context)
    {
        var found = new Dictionary<int, TypeKey>();
        var rejected = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.StoreIntrinsic store
                || !TryStoreDestination(store, out var destination, out var offset)
                || destination is not SemanticExpression.Local local
                || !IsScalarAddressType(local.Type)
                || offset != 0
                || !IsFirstFieldOfValueType(store.Arguments[0], parts, context, out var owner))
            {
                continue;
            }

            if (rejected.Contains(local.Id))
            {
                continue;
            }

            if (found.TryGetValue(local.Id, out var existing)
                && !TypeKey.SameDefinition(existing, owner))
            {
                found.Remove(local.Id);
                rejected.Add(local.Id);
                continue;
            }

            found[local.Id] = owner;
        }

        InferHomogeneousSpillSlots(method, parts, context, found, rejected);
        DropInteriorPointers(method, found);
        DropOutOfBoundsBases(method, parts as IInstanceFieldLookup, context, found);
        DropUnrewrittenPointerReads(method, parts as IInstanceFieldLookup, context, found);
        return found;
    }

    /// <summary>
    /// 非浮点候选是地址局部（如 <c>alloca</c> / 帧指针算出的结构体槽址）：若它在改写不到的地方被当成指针使用
    /// （如传给不匹配的方法调用、存进参数数组、取内部偏移、拷给别的局部），把写端改到新值局部而读端仍读旧地址
    /// 会切断写-读链导致写端被死写消除静默删除。只允许所有读端都能一并改写（或只是负/越界偏移算相邻栈槽）的候选晋升。
    /// </summary>
    private static void DropUnrewrittenPointerReads(
        SemanticMethod method,
        IInstanceFieldLookup? sizes,
        TypeKey context,
        Dictionary<int, TypeKey> found)
    {
        if (found.Count == 0)
        {
            return;
        }

        // 浮点标量被 SSA 与结构体槽并到同一号时，原来的浮点算术属于标量本身，照旧保留。
        var pointerCandidates = new Dictionary<int, (TypeKey Owner, int? Size)>();
        var floatLocals = new HashSet<int>();
        foreach (var local in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>())
        {
            if (found.ContainsKey(local.Id) && local.Type is TypeConstraint.Float)
            {
                floatLocals.Add(local.Id);
            }
        }

        foreach (var (id, owner) in found)
        {
            if (!floatLocals.Contains(id))
            {
                pointerCandidates[id] = (owner, sizes?.UnboxedInstanceSize(owner, context));
            }
        }

        if (pointerCandidates.Count == 0)
        {
            return;
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic store
                && TryStoreDestinationIndex(store, out var destIndex))
            {
                var hasConstOffset = TryStoreDestination(store, out _, out _);
                for (var index = 0; index < store.Arguments.Length; index++)
                {
                    if (index == destIndex
                        && hasConstOffset
                        && store.Arguments[index] is SemanticExpression.Local dest
                        && pointerCandidates.ContainsKey(dest.Id))
                    {
                        continue;
                    }

                    ScanExpression(store.Arguments[index]);
                }

                continue;
            }

            if (statement is SemanticStatement.Assign assign)
            {
                if (assign.Target is not SemanticExpression.Local)
                {
                    ScanExpression(assign.Target);
                }

                ScanExpression(assign.Value);
                continue;
            }

            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                ScanExpression(root);
            }
        }

        void ScanExpression(SemanticExpression expression)
        {
            switch (expression)
            {
                case SemanticExpression.Local local when pointerCandidates.ContainsKey(local.Id):
                    found.Remove(local.Id);
                    pointerCandidates.Remove(local.Id);
                    return;

                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [SemanticExpression.Local partBasis, var lane]
                } when pointerCandidates.ContainsKey(partBasis.Id)
                    && SemanticConstants.TryInt64(lane, out var partIndex)
                    && partIndex is >= 0 and <= 7:
                    return;

                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments: [SemanticExpression.Local loadBasis, ..] loadArgs
                } when pointerCandidates.ContainsKey(loadBasis.Id)
                    && (loadArgs.Length < 2 || SemanticConstants.TryInt64(loadArgs[1], out _)):
                    return;

                case SemanticExpression.Call call:
                    if (call.Receiver is { } receiver
                        && !(receiver is SemanticExpression.Local recvLocal
                            && pointerCandidates.TryGetValue(recvLocal.Id, out var recvInfo)
                            && CanRewriteReceiver(call, recvInfo.Owner)))
                    {
                        ScanExpression(receiver);
                    }

                    for (var index = 0; index < call.Arguments.Length; index++)
                    {
                        var argument = call.Arguments[index];
                        if (argument is SemanticExpression.Local argLocal
                            && pointerCandidates.TryGetValue(argLocal.Id, out var argInfo)
                            && CanRewriteArgument(call, index, argInfo.Owner))
                        {
                            continue;
                        }

                        ScanExpression(argument);
                    }

                    return;

                // alloca 链上以本槽地址加减常量算相邻槽地址（偏移落在 [0, sizeof) 之外）不别名本槽内容。
                case SemanticExpression.Binary { Operator: "+" or "-", Left: SemanticExpression.Local baseLocal, Right: var right }
                    when pointerCandidates.TryGetValue(baseLocal.Id, out var baseInfo)
                        && SemanticConstants.TryInt64(right, out var delta)
                        && IsDisjointSlotOffset(expression is SemanticExpression.Binary { Operator: "-" } ? -delta : delta, baseInfo.Size):
                    return;

                case SemanticExpression.Binary { Operator: "+", Left: var left, Right: SemanticExpression.Local baseLocal }
                    when pointerCandidates.TryGetValue(baseLocal.Id, out var baseInfo)
                        && SemanticConstants.TryInt64(left, out var delta)
                        && IsDisjointSlotOffset(delta, baseInfo.Size):
                    return;
            }

            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                ScanExpression(child);
            }
        }

        static bool IsDisjointSlotOffset(long offset, int? size) =>
            offset < 0 || (size is > 0 && offset >= size.Value);
    }

    private static bool CanRewriteReceiver(SemanticExpression.Call call, TypeKey owner) =>
        call.Method is { DeclaringType: var declaring }
        && TypeKey.SameDefinition(declaring, owner);

    private static bool CanRewriteArgument(SemanticExpression.Call call, int index, TypeKey owner)
    {
        if (call.ParameterTypes.IsDefault || index >= call.ParameterTypes.Length)
        {
            return false;
        }

        return call.ParameterTypes[index] switch
        {
            TypeConstraint.ManagedByRef { Type: { } byRefType } => TypeKey.SameDefinition(byRefType, owner),
            TypeConstraint.ManagedValue { Type: var valueType } => TypeKey.SameDefinition(valueType, owner),
            _ => false
        };
    }

    /// <summary>
    /// 对托管引用做加减（<c>x10 = x9 + x8·12</c>，x9 是数组引用加 40）算出的是堆上的内部指针，不是被 SSA 并进同一号的标量溢出槽。
    /// tr LTUtility.reverse 交换首尾元素的右游标就是这样算出来、循环里 <c>str s0, [x10], #-12</c> 往回走，读写 <c>[x10 - 8]</c> 的 xy
    /// 与 <c>[x10]</c> 的 z；它既存 float 又被成对读，以前整个游标被换成一颗 <c>Vector2</c> 局部，右端那一半静默丢了。
    /// 看局部的每次赋值（拷贝、写回寻址顺着往回找）：有一次是对引用 / byref 的加减就不认。
    /// </summary>
    private static void DropInteriorPointers(SemanticMethod method, Dictionary<int, TypeKey> found)
    {
        if (found.Count == 0)
        {
            return;
        }

        var assigned = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local)
            .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
            .ToDictionary(group => group.Key, group => group.Select(assign => assign.Value).ToList());
        foreach (var id in found.Keys.ToList())
        {
            if (Interior(id, 0))
            {
                found.Remove(id);
            }
        }

        bool Interior(int id, int depth) =>
            depth < 4
            && assigned.TryGetValue(id, out var values)
            && values.Any(value => value switch
            {
                SemanticExpression.Binary { Operator: "+" or "-" } binary => IsReference(binary.Left.Type) || IsReference(binary.Right.Type),
                SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.subtract" } => true,
                SemanticExpression.RuntimeIntrinsic { Name: "arm64.store_writeback" or "arm64.address_writeback", Arguments: [SemanticExpression.Local source, ..] } =>
                    source.Id != id && Interior(source.Id, depth + 1),
                SemanticExpression.Local source => source.Id != id && Interior(source.Id, depth + 1),
                _ => false
            });
    }

    private static bool IsReference(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef;

    /// <summary>
    /// 一颗值类型槽的地址只会在 <c>[0, 体积)</c> 里访存。由栈指针算出来的基址（<c>x21 = sp + 144</c>）还读写到体积之外
    /// （<c>load.compound(x21, 2304)</c> 对 40 字节的 ObscuredDouble），它是一片帧区域的基址，偏移 0 上恰好放着这颗值——
    /// 整片改成这颗局部，别的临时就都读错了。不是从栈指针算出来的（被 SSA 并进同一号的标量溢出槽）不在此列；量不到体积时照旧。
    /// </summary>
    private static void DropOutOfBoundsBases(
        SemanticMethod method,
        IInstanceFieldLookup? sizes,
        TypeKey context,
        Dictionary<int, TypeKey> found)
    {
        if (sizes is null || found.Count == 0)
        {
            return;
        }

        var definitions = SemanticDefinitions.Collect(method);
        var frameBases = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Where(local => found.ContainsKey(local.Id))
            .DistinctBy(local => local.Id)
            .Where(local => definitions.ContainsKey(local.Id) && FramePointerAddressFolding.TryFrameOffset(local, definitions, out _))
            .Select(local => local.Id)
            .ToHashSet();
        var limits = found
            .Where(entry => frameBases.Contains(entry.Key))
            .ToDictionary(entry => entry.Key, entry => sizes.UnboxedInstanceSize(entry.Value, context));
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.StoreIntrinsic store
                    && TryStoreDestination(store, out var destination, out var offset)
                    && destination is SemanticExpression.Local written)
                {
                    Check(written.Id, offset);
                }

                foreach (var expression in SemanticExpressionWalk.All(statement))
                {
                    if (expression is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown" or "load.compound",
                            Arguments: [SemanticExpression.Local basis, var displacement]
                        }
                        && SemanticConstants.TryInt64(displacement, out var at))
                    {
                        Check(basis.Id, at);
                    }
                }
            }
        }

        void Check(int id, long offset)
        {
            if (limits.TryGetValue(id, out var size)
                && size is { } bytes
                && (offset < 0 || offset >= bytes))
            {
                found.Remove(id);
                limits.Remove(id);
            }
        }
    }

    /// <summary>
    /// 标量号上只有立即数 / 计算结果，没有「0 号字段」当证人：
    /// 必须同时看到对它的 compound 读，才把它拆成 2 元 HFA 槽。
    /// </summary>
    private static void InferHomogeneousSpillSlots(
        SemanticMethod method,
        IValueTypePartLookup parts,
        TypeKey context,
        Dictionary<int, TypeKey> found,
        HashSet<int> rejected)
    {
        var stored = new HashSet<int>();
        var loaded = new HashSet<int>();
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound" or "load.compound_part",
                    Arguments: [SemanticExpression.Local basis, ..]
                }
                && IsScalarAddressType(basis.Type))
            {
                loaded.Add(basis.Id);
            }
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.StoreIntrinsic store
                || !TryStoreDestination(store, out var destination, out var offset)
                || destination is not SemanticExpression.Local local
                || !IsScalarAddressType(local.Type)
                || offset != 0
                || !IsFloatLane(store.Arguments[0]))
            {
                continue;
            }

            stored.Add(local.Id);
        }

        foreach (var id in stored)
        {
            if (!loaded.Contains(id) || rejected.Contains(id) || found.ContainsKey(id))
            {
                continue;
            }

            if (TryHomogeneousSlotType(method, id, parts, context, out var owner))
            {
                found[id] = owner;
            }
        }
    }

    private static bool IsFloatLane(SemanticExpression value) =>
        value.Type is TypeConstraint.Float
        || value is SemanticExpression.Constant { Value: float or double };

    private static bool TryHomogeneousSlotType(
        SemanticMethod method,
        int slotId,
        IValueTypePartLookup parts,
        TypeKey context,
        out TypeKey owner)
    {
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Local
                {
                    Type: TypeConstraint.ManagedValue { Type: { } typed }
                }
                && IsTwoFloatAggregate(typed, parts, context))
            {
                owner = typed;
                return true;
            }
        }

        if (IsTwoFloatAggregate(WellKnownVector2, parts, context))
        {
            owner = WellKnownVector2;
            return true;
        }

        owner = default;
        return false;
    }

    private static bool IsTwoFloatAggregate(
        TypeKey owner,
        IValueTypePartLookup parts,
        TypeKey context) =>
        parts.FindInstanceFieldByLayoutIndex(owner, 0, context) is { Type: TypeConstraint.Float }
        && parts.FindInstanceFieldByLayoutIndex(owner, 1, context) is { Type: TypeConstraint.Float }
        && parts.FindInstanceFieldByLayoutIndex(owner, 2, context) is null;

    private static SemanticStatement RewriteStatement(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression.Local> replacements,
        IValueTypePartLookup parts,
        TypeKey context,
        ref int folded)
    {
        if (statement is SemanticStatement.StoreIntrinsic store
            && TryStoreDestinationIndex(store, out var destIndex)
            && TryStoreDestination(store, out _, out var storeOffset))
        {
            var arguments = store.Arguments;
            var changed = false;
            SemanticExpression.Local? destSlot = null;
            for (var index = 0; index < arguments.Length; index++)
            {
                SemanticExpression next;
                if (index == destIndex
                    && arguments[index] is SemanticExpression.Local dest
                    && replacements.TryGetValue(dest.Id, out var slot))
                {
                    next = slot;
                    destSlot = slot;
                }
                else
                {
                    var count = folded;
                    next = SemanticExpressionRewrite.Expression(
                        arguments[index],
                        expression => RewriteLoad(expression, replacements, parts, context, ref count));
                    folded = count;
                }

                if (!ReferenceEquals(next, arguments[index]))
                {
                    arguments = arguments.SetItem(index, next);
                    changed = true;
                    folded++;
                }
            }

            if (destSlot is { } typed
                && storeOffset == 0
                && TryWholeValueFromFirstField(arguments[0], typed, parts, context, out var whole))
            {
                folded++;
                return new SemanticStatement.Assign(typed, whole, store.Evidence);
            }

            return changed ? store with { Arguments = arguments } : statement;
        }

        var mappedCount = folded;
        var mapped = SemanticExpressionMap.Map(
            statement,
            expression => RewriteLoad(expression, replacements, parts, context, ref mappedCount));
        folded = mappedCount;
        return mapped;
    }

    private static SemanticExpression RewriteLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression.Local> replacements,
        IValueTypePartLookup parts,
        TypeKey context,
        ref int folded)
    {
        if (expression is SemanticExpression.Call call)
        {
            var nextReceiver = call.Receiver;
            var changed = false;
            if (nextReceiver is SemanticExpression.Local receiverLocal
                && replacements.TryGetValue(receiverLocal.Id, out var receiverSlot)
                && CanRewriteReceiver(call, OwnerOf(receiverSlot)))
            {
                nextReceiver = receiverSlot;
                changed = true;
                folded++;
            }

            var nextArguments = call.Arguments;
            for (var index = 0; index < nextArguments.Length; index++)
            {
                if (nextArguments[index] is SemanticExpression.Local argLocal
                    && replacements.TryGetValue(argLocal.Id, out var argSlot)
                    && CanRewriteArgument(call, index, OwnerOf(argSlot)))
                {
                    nextArguments = nextArguments.SetItem(index, argSlot);
                    changed = true;
                    folded++;
                }
            }

            return changed
                ? call with { Receiver = nextReceiver, Arguments = nextArguments }
                : call;
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [SemanticExpression.Local partBasis, var lane]
            }
            && replacements.TryGetValue(partBasis.Id, out var partSlot)
            && SemanticConstants.TryInt64(lane, out var partIndex)
            && partIndex is >= 0 and <= 7
            && parts.FindInstanceFieldByLayoutIndex(OwnerOf(partSlot), (int)partIndex, context)
                is { } part)
        {
            folded++;
            return new SemanticExpression.Field(
                part.Key,
                partSlot,
                false,
                part.Type,
                expression.Evidence);
        }

        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [SemanticExpression.Local basis, ..] arguments
            } load
            || !replacements.TryGetValue(basis.Id, out var slot))
        {
            return expression;
        }

        var offset = 0L;
        if (arguments.Length >= 2
            && !SemanticConstants.TryInt64(arguments[1], out offset))
        {
            return expression;
        }

        folded++;
        if (offset == 0
            && expression.Type is TypeConstraint.Float { Width: <= 32 })
        {
            return parts.FindInstanceFieldByLayoutIndex(OwnerOf(slot), 0, context) is { } first
                ? new SemanticExpression.Field(first.Key, slot, false, first.Type, expression.Evidence)
                : slot;
        }

        if (offset == 0)
        {
            return slot;
        }

        return load with { Arguments = arguments.SetItem(0, slot) };
    }

    private static TypeKey OwnerOf(SemanticExpression.Local slot) =>
        slot.Type is TypeConstraint.ManagedValue { Type: { } type }
            ? type
            : new TypeKey("", "", "");

    /// <summary>
    /// 0 号字段与整颗 T 同址。新建的 T / 装在寄存器里的 2 元 HFA 经这一路溅出，
    /// 就是 <c>slot = value</c>，不是再写一遍第一字段。
    /// </summary>
    private static bool TryWholeValueFromFirstField(
        SemanticExpression value,
        SemanticExpression.Local slot,
        IValueTypePartLookup parts,
        TypeKey context,
        out SemanticExpression whole)
    {
        whole = null!;
        if (!IsFirstFieldOfValueType(value, parts, context, out var owner)
            || slot.Type is not TypeConstraint.ManagedValue { Type: var slotType }
            || !TypeKey.SameDefinition(owner, slotType)
            || UnwrapNumericConvert(value) is not SemanticExpression.Field { Receiver: { } receiver })
        {
            return false;
        }

        if (receiver is SemanticExpression.NewObject
            || IsTwoFloatAggregate(owner, parts, context))
        {
            whole = receiver;
            return true;
        }

        return false;
    }

    private static SemanticExpression UnwrapNumericConvert(SemanticExpression value)
    {
        while (true)
        {
            switch (value)
            {
                case SemanticExpression.Unary
                {
                    Operator: "float_convert" or "int_convert" or "uint_convert" or "cast"
                        or "sign_extend" or "zero_extend" or "truncate" or "abi.return_cast",
                    Operand: { } inner
                }:
                    value = inner;
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "float_convert" or "int_convert" or "uint_convert" or "cast",
                    Arguments: [var inner, ..]
                }:
                    value = inner;
                    continue;
                default:
                    return value;
            }
        }
    }

    private static bool IsFirstFieldOfValueType(
        SemanticExpression value,
        IValueTypePartLookup parts,
        TypeKey context,
        out TypeKey owner)
    {
        owner = default!;
        if (UnwrapNumericConvert(value) is not SemanticExpression.Field
                {
                    Receiver: { } receiver,
                    IsStatic: false
                } field
            || receiver.Type is not TypeConstraint.ManagedValue { Type: { } type }
            || !TypeKey.SameDefinition(field.Key.DeclaringType, type)
            || parts.FindInstanceFieldByLayoutIndex(type, 0, context) is not { } first
            || first.Key.Name != field.Key.Name)
        {
            return false;
        }

        owner = type;
        return true;
    }

    private static bool IsScalarAddressType(TypeConstraint type) =>
        type is TypeConstraint.Float or TypeConstraint.Integer or TypeConstraint.Unknown;

    private static bool TryStoreDestination(
        SemanticStatement.StoreIntrinsic store,
        out SemanticExpression destination,
        out long offset)
    {
        destination = null!;
        offset = 0;
        if (!TryStoreDestinationIndex(store, out var index))
        {
            return false;
        }

        destination = store.Arguments[index];
        if (store.Name == "store.unknown" && store.Arguments.Length == 3)
        {
            return SemanticConstants.TryInt64(store.Arguments[2], out offset);
        }

        if (store.Name == "store.compound" && store.Arguments.Length == 4)
        {
            return SemanticConstants.TryInt64(store.Arguments[3], out offset);
        }

        if (store.Name == "store.compound"
            && store.Arguments.Length == 3
            && SemanticConstants.TryInt64(store.Arguments[2], out offset)
            && store.Arguments[1] is not SemanticExpression.Constant)
        {
            return true;
        }

        offset = 0;
        return true;
    }

    private static bool TryStoreDestinationIndex(
        SemanticStatement.StoreIntrinsic store,
        out int index)
    {
        index = -1;
        switch (store.Name, store.Arguments.Length)
        {
            case ("store.unknown", >= 2):
                index = 1;
                return true;
            case ("store.compound", 4):
                index = 2;
                return true;
            case ("store.compound", 3) when store.Arguments[2] is SemanticExpression.Constant
                && store.Arguments[1] is not SemanticExpression.Constant:
                index = 1;
                return true;
            case ("store.compound", 3):
                index = 2;
                return true;
            default:
                return false;
        }
    }

    private static int NextLocalId(SemanticMethod method)
    {
        var max = -1;
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Local local)
            {
                max = Math.Max(max, local.Id);
            }
        }

        return max + 1;
    }
}
