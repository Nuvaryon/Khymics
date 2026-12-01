using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record FieldwiseValueCopyFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 大值类型按字段抄写时，clang 常把其中几段编成 SIMD <c>ldp/ldr q</c>。
/// 地址 SSA 一旦和旁边的标量 / 调用方 <c>this</c> 并到同一号，对应字段就变成
/// <c>load.compound(float, 0)</c>、<c>dest.m00 = whole</c> 或
/// <c>dest.m11 = camera</c> 这类 leftover。
///
/// 同一块里若至少两个对应字段已经是 <c>dest.f = src.f</c>（或经一层局部转发），
/// 其余对 <c>dest</c> 的 leftover 字段写补成 <c>src</c> 的同名字段。
/// 只认 leftover（访存 intrinsic、类型对不上的整颗结构体 / 引用），不改立即数和
/// 已经成型的字段读。与 Unity / metadata 版本无关：这是 AAPCS64 下非 HFA
/// 大结构体按内存聚合拷贝的常规展开。
/// </summary>
public static class FieldwiseValueCopyFolding
{
    private const int MinCorrespondingFields = 2;

    public static FieldwiseValueCopyFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var writes = Collect(block);
            if (writes.Count == 0)
            {
                continue;
            }

            var replacements = new Dictionary<int, SemanticStatement>();
            foreach (var group in writes.Values)
            {
                // 同一个值类型的整颗值写进它自己的一个字段（`ldr x8, [V]; str x8, [D]` 按 lane 0 约定前递成了 V）：值类型装不下自己，这只能是 V 的同一个字段。
                foreach (var write in group)
                {
                    if (write.Value is SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var whole } } value
                        && write.Target.Type is not TypeConstraint.ManagedValue
                        && value.Id != write.Destination.Id
                        && TryOwner(write.Destination, write.Target, out var container)
                        && TypeKey.SameDefinition(whole, container))
                    {
                        replacements[write.Index] = write.Assign with
                        {
                            Value = new SemanticExpression.Field(write.Target.Key, value, false, write.Target.Type, write.Assign.Evidence)
                        };
                        folded++;
                    }
                }

                if (!TryDominantSource(group, definitions, block, out var source, out var owner, out var read))
                {
                    continue;
                }

                foreach (var write in group.Where(item => !replacements.ContainsKey(item.Index)))
                {
                    // 补回的是锚点读源那一刻的字段：源在那之后、这次写之前被改写过（g2 Car.GetWorldInverseInertia 那块帧随后当 Internal_Transpose 的 sret），
                    // 在这里重读就成了改写之后的字段（错码），不补。
                    if (!IsLeftoverValue(write.Value, write.Target.Type, owner, definitions)
                        || MutatedBetween(block, source, read, write.Index))
                    {
                        continue;
                    }

                    replacements[write.Index] = write.Assign with
                    {
                        Value = new SemanticExpression.Field(
                            write.Target.Key,
                            source,
                            false,
                            write.Target.Type,
                            write.Assign.Evidence)
                    };
                    folded++;
                }
            }

            if (replacements.Count == 0)
            {
                continue;
            }

            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                statements.Add(
                    replacements.TryGetValue(index, out var replaced)
                        ? replaced
                        : block.Statements[index]);
            }

            rewritten[block.Id] = new SemanticBlock(
                block.Id,
                statements.ToImmutable(),
                block.ExceptionSuccessors);
        }

        return folded == 0
            ? new FieldwiseValueCopyFoldingResult(method, 0)
            : new FieldwiseValueCopyFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static Dictionary<int, List<FieldWrite>> Collect(SemanticBlock block)
    {
        var writes = new Dictionary<int, List<FieldWrite>>();
        for (var index = 0; index < block.Statements.Length; index++)
        {
            if (block.Statements[index] is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field
                    {
                        IsStatic: false,
                        Receiver: SemanticExpression.Local destination
                    } target
                } assign
                || !TryOwner(destination, target, out _))
            {
                continue;
            }

            if (!writes.TryGetValue(destination.Id, out var group))
            {
                group = [];
                writes[destination.Id] = group;
            }

            group.Add(new FieldWrite(index, destination, target, assign.Value, assign));
        }

        return writes;
    }

    /// <summary>
    /// 锚点（已经是 <c>dest.f = src.f</c> 的那几次写）最多的源。每个锚点读源的那一刻要在本块里：直接读就是那次写，
    /// 经局部转手就是那颗局部的定义处。几个锚点之间源被改写过，它们看到的不是同一颗值，不认。
    /// <paramref name="read"/> 是最后一个锚点读源的位置。
    /// </summary>
    private static bool TryDominantSource(
        List<FieldWrite> writes,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        SemanticBlock block,
        out SemanticExpression.Local source,
        out TypeKey owner,
        out int read)
    {
        source = null!;
        owner = default;
        read = -1;
        var counts = new Dictionary<int, (SemanticExpression.Local Local, TypeKey Owner, List<int> Reads)>();
        foreach (var write in writes)
        {
            if (!TryCorrespondingSource(write, definitions, out var receiver, out var writeOwner)
                || ReadPoint(block, write) is not { } point)
            {
                continue;
            }

            if (counts.TryGetValue(receiver.Id, out var existing))
            {
                existing.Reads.Add(point);
                continue;
            }

            counts[receiver.Id] = (receiver, writeOwner, [point]);
        }

        var best = 0;
        foreach (var entry in counts.Values)
        {
            if (entry.Reads.Count < MinCorrespondingFields
                || entry.Reads.Count <= best
                || MutatedBetween(block, entry.Local, entry.Reads.Min(), entry.Reads.Max()))
            {
                continue;
            }

            best = entry.Reads.Count;
            source = entry.Local;
            owner = entry.Owner;
            read = entry.Reads.Max();
        }

        return best >= MinCorrespondingFields;
    }

    /// <summary>这次写的值在本块里哪一处读的源：顺着本块里的单次赋值往回找到那次字段读；找不到（定义在别的块）为 null。</summary>
    private static int? ReadPoint(SemanticBlock block, FieldWrite write)
    {
        var point = write.Index;
        var current = write.Value;
        for (var depth = 0; depth < 4 && current is SemanticExpression.Local local; depth++)
        {
            var defined = -1;
            for (var index = point - 1; index >= 0; index--)
            {
                if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                    && target.Id == local.Id)
                {
                    defined = index;
                    current = assign.Value;
                    break;
                }
            }

            if (defined < 0)
            {
                return null;
            }

            point = defined;
        }

        return current is SemanticExpression.Field ? point : null;
    }

    /// <summary>
    /// (from, to) 之间有没有改写 <paramref name="source"/> 的语句：整颗重新赋值、写它的字段、经它的地址写，
    /// 或把它整颗交给调用（值类型实例方法的 this、by-ref 实参都可能改它）。
    /// </summary>
    private static bool MutatedBetween(SemanticBlock block, SemanticExpression.Local source, int from, int to)
    {
        for (var index = Math.Min(from, to) + 1; index < Math.Max(from, to); index++)
        {
            var statement = block.Statements[index];
            if (statement is SemanticStatement.Assign { Target: var target })
            {
                var root = target;
                while (root is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver })
                {
                    root = receiver;
                }

                if (root is SemanticExpression.Local written && written.Id == source.Id)
                {
                    return true;
                }
            }

            if (statement is SemanticStatement.StoreIntrinsic store
                && store.Arguments.Any(argument => SemanticExpressionWalk.All(argument).Any(node => node is SemanticExpression.Local found && found.Id == source.Id)))
            {
                return true;
            }

            if (SemanticExpressionWalk.All(statement).Any(node => node switch
                {
                    SemanticExpression.Call call =>
                        call.Receiver is SemanticExpression.Local receiver && receiver.Id == source.Id
                        || call.Arguments.Any(argument => argument is SemanticExpression.Local passed && passed.Id == source.Id),
                    SemanticExpression.RuntimeIntrinsic intrinsic when intrinsic.Name.StartsWith("call.", StringComparison.Ordinal) =>
                        intrinsic.Arguments.Any(argument => argument is SemanticExpression.Local passed && passed.Id == source.Id),
                    _ => false
                }))
            {
                return true;
            }
        }

        return false;
    }

    private static bool TryCorrespondingSource(
        FieldWrite write,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression.Local source,
        out TypeKey owner)
    {
        source = null!;
        owner = default;
        if (SemanticDefinitions.Deref(write.Value, definitions) is not SemanticExpression.Field
            {
                IsStatic: false,
                Receiver: { } receiver,
                Key: var key
            }
            || !SameField(write.Target.Key, key)
            || !TryLocalReceiver(receiver, definitions, out source)
            || source.Id == write.Destination.Id
            || !TryOwner(source, write.Target, out owner)
            || !TryOwner(write.Destination, write.Target, out var destOwner)
            || !TypeKey.SameDefinition(owner, destOwner))
        {
            return false;
        }

        return true;
    }

    private static bool TryLocalReceiver(
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression.Local local)
    {
        local = null!;
        var current = SemanticDefinitions.Deref(receiver, definitions);
        if (current is SemanticExpression.Local derefLocal)
        {
            local = derefLocal;
            return true;
        }

        if (receiver is SemanticExpression.Local direct)
        {
            local = direct;
            return true;
        }

        return false;
    }

    private static bool TryOwner(
        SemanticExpression.Local destination,
        SemanticExpression.Field field,
        out TypeKey owner)
    {
        if (destination.Type is TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } type })
        {
            owner = type;
            return true;
        }

        if (field.Key.DeclaringType.Name.Length > 0)
        {
            owner = field.Key.DeclaringType;
            return true;
        }

        owner = default;
        return false;
    }

    private static bool SameField(FieldKey left, FieldKey right) =>
        left.Name == right.Name
        && TypeKey.SameDefinition(left.DeclaringType, right.DeclaringType);

    private static bool IsLeftoverValue(
        SemanticExpression value,
        TypeConstraint destFieldType,
        TypeKey owner,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        // 先看这句自己写下的类型。全局 Collect 只留每个局部号最后一次赋值，
        // `dest.m11 = x0:Camera` 后面再 `x0 = get_allowHDR()` 时，Deref 会把
        // Camera 盖成整数， leftover 就被漏掉。
        if (IsDirectLeftover(value, destFieldType, owner))
        {
            return true;
        }

        var deref = SemanticDefinitions.Deref(value, definitions);
        return deref is not (SemanticExpression.Field or SemanticExpression.Constant)
            && IsDirectLeftover(deref, destFieldType, owner);
    }

    private static bool IsDirectLeftover(
        SemanticExpression value,
        TypeConstraint destFieldType,
        TypeKey owner)
    {
        if (value is SemanticExpression.Unary unary)
        {
            return IsDirectLeftover(unary.Operand, destFieldType, owner);
        }

        if (value is SemanticExpression.RuntimeIntrinsic { Name: var name }
            && IsLeftoverIntrinsic(name))
        {
            return true;
        }

        if (!IsScalarField(destFieldType))
        {
            return false;
        }

        return value.Type switch
        {
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.Unknown =>
                true,
            TypeConstraint.ManagedValue { Type: { } whole } =>
                TypeKey.SameDefinition(whole, owner),
            _ => false
        };
    }

    private static bool IsScalarField(TypeConstraint type) =>
        type is TypeConstraint.Integer
            or TypeConstraint.Enum
            or TypeConstraint.Float
            or TypeConstraint.Unknown;

    private static bool IsLeftoverIntrinsic(string name) =>
        name is "load.unknown"
            or "load.compound"
            or "load.compound_part"
            or "insert.compound_part"
            or "insert.register_lane"
            or "FromPointer"
            or "ToPointer";

    private readonly record struct FieldWrite(
        int Index,
        SemanticExpression.Local Destination,
        SemanticExpression.Field Target,
        SemanticExpression Value,
        SemanticStatement.Assign Assign);
}
