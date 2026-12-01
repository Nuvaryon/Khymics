using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record RedundantFieldCopyFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 结构体整颗抄写之后紧跟着的逐字段抄写：<c>x = s; x.f = s.f;</c>。
///
/// clang 把 24 字节结构体从字段搬到栈槽是 <c>ldr q0 + ldr x8</c> 再 <c>str q0 + str x8</c>；
/// 前一半被认成整颗 <c>x = s</c>（q 寄存器那 16 字节），后一半的 8 字节落成
/// <c>x.f = s.f</c>——同一颗值里同一个字段，已经在整颗抄写里了。只删「同一块内、
/// 中间没有再写 x / s、也没有调用」的那句。与 Unity / metadata 版本无关。
/// </summary>
public static class RedundantFieldCopyFolding
{
    public static RedundantFieldCopyFoldingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var context = method.Method.DeclaringType;
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements;
            var drop = new HashSet<int>();
            for (var index = 1; index < statements.Length; index++)
            {
                if (IsRedundantFieldCopy(statements, index, definitions, lookup)
                    || IsRestoredRegisterLane(statements, index, lookup, context))
                {
                    drop.Add(index);
                }
            }

            if (drop.Count == 0)
            {
                continue;
            }

            folded += drop.Count;
            rewritten[block.Id] = new SemanticBlock(
                block.Id,
                statements.Where((_, index) => !drop.Contains(index)).ToImmutableArray(),
                block.ExceptionSuccessors);
        }

        return folded == 0
            ? new RedundantFieldCopyFoldingResult(method, 0)
            : new RedundantFieldCopyFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static bool IsRedundantFieldCopy(
        ImmutableArray<SemanticStatement> statements,
        int index,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup)
    {
        if (statements[index] is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Field
                {
                    IsStatic: false,
                    Receiver: { } destination
                } targetField
            } assign
            // 右侧常还是 `x9 = this.price.f` 那个寄存器局部，顺着单赋值定义看。
            || SemanticDefinitions.Deref(assign.Value, definitions) is not SemanticExpression.Field
            {
                IsStatic: false,
                Receiver: { } source
            } valueField
            || !Model.FieldKey.SameDefinition(targetField.Key, valueField.Key) && !SameBytes(targetField, valueField, lookup))
        {
            return false;
        }

        // `a[i].z = a[i].z`：字段拷贝传播把来源换成了刚写进去的那颗元素。值经寄存器局部中转时，读发生在局部的定义处：
        // 从那里到这句之间写过目标（`v2 = p.z; p = v0; p.z = v2`，Vector2 整颗写进 Vector3 把 z 清了，这句是把 z 补回来），就不是空写。
        if (SemanticDefinitions.StructurallyEqual(destination, source))
        {
            return assign.Value is not SemanticExpression.Local carrier
                || !WrittenSinceRead(statements, index, carrier.Id, destination, source);
        }

        for (var earlier = index - 1; earlier >= 0; earlier--)
        {
            var statement = statements[earlier];
            if (statement is SemanticStatement.Assign { Target: var whole, Value: var wholeValue }
                && SemanticDefinitions.StructurallyEqual(whole, destination))
            {
                return SemanticDefinitions.StructurallyEqual(wholeValue, source)
                    || SemanticDefinitions.StructurallyEqual(
                        SemanticDefinitions.Deref(wholeValue, definitions),
                        source);
            }

            // 同一颗值的另一个分量（`.z` 旁边的 `.w`）还没删，不是冲突。
            if (IsSiblingFieldCopy(statement, destination, source, definitions))
            {
                continue;
            }

            if (Writes(statement, destination, source))
            {
                return false;
            }
        }

        return false;
    }

    /// <summary>
    /// 两种类型的字段，在各自值类型里是同一段字节（<c>x.uv3 = color; x.uv3.z = color.b</c>：Color 到 Vector4 的隐式转换内联成整颗抄写，
    /// 后面的 lane 写的就是前面已经抄过去的那一格）。
    /// </summary>
    private static bool SameBytes(SemanticExpression.Field target, SemanticExpression.Field value, IInstanceFieldLookup? lookup) =>
        lookup is not null
        && target.Type.Equals(value.Type)
        && OffsetOf(target.Key, lookup) is { } offset
        && offset == OffsetOf(value.Key, lookup);

    private static long? OffsetOf(Model.FieldKey field, IInstanceFieldLookup lookup)
    {
        foreach (var (offset, binding) in lookup.CompleteUnboxedInstanceFields(field.DeclaringType) ?? [])
        {
            if (binding.Key.Name == field.Name)
            {
                return offset;
            }
        }

        return null;
    }

    private static bool IsSiblingFieldCopy(
        SemanticStatement statement,
        SemanticExpression destination,
        SemanticExpression source,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { IsStatic: false, Receiver: { } written },
                Value: var value
            })
        {
            return false;
        }

        if (!SemanticDefinitions.StructurallyEqual(written, destination))
        {
            return false;
        }

        return SemanticDefinitions.Deref(value, definitions) is SemanticExpression.Field
        {
            IsStatic: false,
            Receiver: { } valueOwner
        } && SemanticDefinitions.StructurallyEqual(valueOwner, source);
    }

    /// <summary>
    /// 局部 <paramref name="carrier"/> 在本块里定义（读出来源）之后、第 <paramref name="index"/> 句之前，有语句写过目标或来源。
    /// 定义不在本块时，本块里这句之前的任何写都算。
    /// </summary>
    private static bool WrittenSinceRead(
        ImmutableArray<SemanticStatement> statements,
        int index,
        int carrier,
        SemanticExpression destination,
        SemanticExpression source)
    {
        for (var earlier = index - 1; earlier >= 0; earlier--)
        {
            if (statements[earlier] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var defined } }
                && defined == carrier)
            {
                return false;
            }

            if (Writes(statements[earlier], destination, source))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>中间的语句改了目标或来源（含它们的字段），或有调用可能改来源。</summary>
    private static bool Writes(
        SemanticStatement statement,
        SemanticExpression destination,
        SemanticExpression source)
    {
        if (statement is SemanticStatement.Assign { Target: var target })
        {
            if (target is SemanticExpression.Field { Receiver: { } written }
                && SemanticDefinitions.StructurallyEqual(written, destination))
            {
                return true;
            }

            var root = target;
            while (root is SemanticExpression.Field { Receiver: { } receiver })
            {
                root = receiver;
            }

            if (destination is SemanticExpression.Local destinationLocal
                && root is SemanticExpression.Local writtenLocal
                && writtenLocal.Id == destinationLocal.Id)
            {
                return true;
            }

            if (SemanticDefinitions.StructurallyEqual(root, source)
                || SemanticExpressionWalk.All(source).Any(item => SemanticDefinitions.StructurallyEqual(item, root)))
            {
                return true;
            }
        }

        return statement is SemanticStatement.StoreIntrinsic
            || SemanticExpressionWalk.All(statement).Any(item => item is SemanticExpression.Call);
    }

    /// <summary>
    /// 9–16 字节非 HFA 值类型 V 在 x0:x1 里写进同类型存储 S 时分两次写：首寄存器收成 <c>S = V</c> 后，
    /// 紧跟着的 <c>S.f = load.register_lane(V, 1)</c>（f 在 S 的偏移 8）写的是同一颗值的同一段字节。
    /// </summary>
    private static bool IsRestoredRegisterLane(
        ImmutableArray<SemanticStatement> statements,
        int index,
        IInstanceFieldLookup? lookup,
        Model.TypeKey context) =>
        lookup is not null
        && statements[index] is SemanticStatement.Assign
        {
            Target: SemanticExpression.Field { Receiver: { Type: TypeConstraint.ManagedValue { Type: var owner } } storage } field,
            Value: var value
        }
        && RegisterLanes.TryLoadLane(value, out var aggregate, out var lane)
        && lane == 1
        && lookup.FindInstanceField(owner, RegisterLanes.LaneBytes, context) is { } atLane
        && atLane.Key.Name == field.Key.Name
        && Model.TypeKey.SameDefinition(atLane.Key.DeclaringType, field.Key.DeclaringType)
        && statements[index - 1] is SemanticStatement.Assign { Target: var whole, Value: var stored }
        && SemanticDefinitions.StructurallyEqual(whole, storage)
        && SemanticDefinitions.StructurallyEqual(stored, aggregate);

    /// <summary>
    /// 同一块里紧接着把同一个纯值再写进同一个纯存储位置（<c>f = (D)v; f = (D)v;</c>，如写屏障恢复出的重复字段写），
    /// 中间只隔着给无关局部的纯赋值时删掉后一句。
    /// </summary>
    public static RedundantFieldCopyFoldingResult DropRepeatedStores(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var drop = new HashSet<int>();
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (drop.Contains(index)
                    || block.Statements[index] is not SemanticStatement.Assign store
                    || !IsPureStoreExpr(store.Target)
                    || !IsPureStoreExpr(store.Value))
                {
                    continue;
                }

                var mentioned = SemanticExpressionWalk.All(store.Target)
                    .Concat(SemanticExpressionWalk.All(store.Value))
                    .OfType<SemanticExpression.Local>()
                    .Select(local => local.Id)
                    .ToHashSet();
                for (var next = index + 1; next < block.Statements.Length; next++)
                {
                    if (block.Statements[next] is not SemanticStatement.Assign later)
                    {
                        break;
                    }

                    if (SemanticDefinitions.StructurallyEqual(later.Target, store.Target)
                        && SemanticDefinitions.StructurallyEqual(later.Value, store.Value))
                    {
                        drop.Add(next);
                        continue;
                    }

                    if (later.Target is not SemanticExpression.Local local
                        || mentioned.Contains(local.Id)
                        || !IsPureStoreExpr(later.Value))
                    {
                        break;
                    }
                }
            }

            if (drop.Count == 0)
            {
                continue;
            }

            folded += drop.Count;
            rewritten[block.Id] = block with
            {
                Statements = [.. block.Statements.Where((_, index) => !drop.Contains(index))]
            };
        }

        return folded == 0
            ? new RedundantFieldCopyFoldingResult(method, 0)
            : new RedundantFieldCopyFoldingResult(
                AccessPathFolding.WithBlocks(method, method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block))),
                folded);
    }

    private static bool IsPureStoreExpr(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).All(node => node is SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Constant
            or SemanticExpression.Field
            or SemanticExpression.ArrayElement
            or SemanticExpression.Unary
            or SemanticExpression.Binary);
}
