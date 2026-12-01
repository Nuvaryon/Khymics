using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record ValueTypeReconstructFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把「default(T) 再按字段从同一颗 src 填回去」收成 <c>src</c>。
///
/// AAPCS64 用 x0/x1 返回 9–16 字节值类型时，clang 拆成 lane，折叠层先写成
/// <c>T tmp = default; tmp.a = src.a; tmp.b = src.b; return tmp;</c>。
/// 源码就是 <c>return src</c>。整颗 memcpy 被拆成字段写之后也是这个形状。
/// 字段表对不上、只填了部分字段、或各字段来自不同接收者，就原样保留。
/// 与 Unity / metadata 版本无关：这是值类型按字段拷贝的 ABI 降低。
/// </summary>
public static class ValueTypeReconstructFolding
{
    public static ValueTypeReconstructFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is not IValueTypePartLookup parts)
        {
            return new ValueTypeReconstructFoldingResult(method, 0);
        }

        var replacements = CollectReplacements(method, parts, out var capturedLocals);
        if (replacements.Count == 0 && capturedLocals.Count == 0)
        {
            return new ValueTypeReconstructFoldingResult(method, 0);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            var emittedInPlace = new HashSet<int>();
            foreach (var statement in block.Statements)
            {
                if (IsReconstructionAssign(statement, replacements))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                // 被 lambda 捕获的局部不能整颗删掉再代进外层使用点（SemanticExpressionRewrite 不进 lambda 体，
                // 且把循环里的 arr[i] 代进闭包会改变捕获语义）：把逐字段写就地收成 `local = source`，保留变量定义。
                if (TryRewriteCapturedReconstruction(statement, capturedLocals, emittedInPlace, out var inPlace))
                {
                    folded++;
                    changed = true;
                    if (inPlace is not null)
                    {
                        statements.Add(inPlace);
                    }

                    continue;
                }

                var next = replacements.Count == 0
                    ? statement
                    : SemanticExpressionRewrite.Statement(
                        statement,
                        expression => Replace(expression, replacements, ref folded));
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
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
            ? new ValueTypeReconstructFoldingResult(method, 0)
            : new ValueTypeReconstructFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    public static bool SameMemberName(string? left, string? right)
    {
        if (string.IsNullOrEmpty(left) || string.IsNullOrEmpty(right))
        {
            return false;
        }

        return string.Equals(MemberStem(left), MemberStem(right), StringComparison.OrdinalIgnoreCase);
    }

    private static Dictionary<int, SemanticExpression> CollectReplacements(
        SemanticMethod method,
        IValueTypePartLookup parts,
        out Dictionary<int, (SemanticExpression.Local Local, SemanticExpression Source, bool DropDefault)> capturedLocals)
    {
        capturedLocals = [];
        var captured = new HashSet<int>();
        var defaults = new Dictionary<int, (TypeKey Type, int BlockId, SemanticExpression.Local Target)>();
        var writes = new Dictionary<int, List<(string Name, SemanticExpression Source, int BlockId)>>();
        var otherWrites = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                foreach (var lambda in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Lambda>())
                {
                    foreach (var local in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
                    {
                        captured.Add(local.Id);
                    }
                }

                if (statement is not SemanticStatement.Assign assign)
                {
                    continue;
                }

                if (assign.Target is SemanticExpression.Local localTarget)
                {
                    if (IsDefaultValue(assign.Value)
                        && (assign.Value.Type as TypeConstraint.ManagedValue ?? localTarget.Type as TypeConstraint.ManagedValue)
                            is { Type: { } type })
                    {
                        defaults[localTarget.Id] = (type, block.Id, localTarget);
                        continue;
                    }

                    otherWrites.Add(localTarget.Id);
                    continue;
                }

                if (assign.Target is SemanticExpression.Field
                    {
                        IsStatic: false,
                        Receiver: SemanticExpression.Local receiver,
                        Key.Name: { } fieldName
                    })
                {
                    if (!writes.TryGetValue(receiver.Id, out var assigned))
                    {
                        assigned = [];
                        writes[receiver.Id] = assigned;
                    }

                    assigned.Add((fieldName, assign.Value, block.Id));
                }
            }
        }

        var definitions = SemanticDefinitions.Collect(method);
        var replacements = new Dictionary<int, SemanticExpression>();
        foreach (var (id, info) in defaults)
        {
            if (otherWrites.Contains(id)
                || !writes.TryGetValue(id, out var assigned)
                || !TryWholeCopy(
                    assigned.Select(item => (item.Name, item.Source)).ToList(),
                    info.Type,
                    method.Method.DeclaringType,
                    parts,
                    definitions,
                    out var source))
            {
                continue;
            }

            if (captured.Contains(id))
            {
                var writeBlocks = assigned.Select(item => item.BlockId).Distinct().ToList();
                if (writeBlocks.Count == 1)
                {
                    capturedLocals[id] = (info.Target, source, DropDefault: writeBlocks[0] == info.BlockId);
                }

                continue;
            }

            replacements[id] = source;
        }

        return replacements;
    }

    private static bool TryRewriteCapturedReconstruction(
        SemanticStatement statement,
        IReadOnlyDictionary<int, (SemanticExpression.Local Local, SemanticExpression Source, bool DropDefault)> capturedLocals,
        HashSet<int> emittedInPlace,
        out SemanticStatement? replacement)
    {
        replacement = null;
        if (statement is not SemanticStatement.Assign assign)
        {
            return false;
        }

        if (assign.Target is SemanticExpression.Local local
            && capturedLocals.TryGetValue(local.Id, out var info)
            && info.DropDefault)
        {
            return true;
        }

        if (assign.Target is SemanticExpression.Field
            {
                IsStatic: false,
                Receiver: SemanticExpression.Local receiver
            }
            && capturedLocals.TryGetValue(receiver.Id, out info))
        {
            if (emittedInPlace.Add(receiver.Id))
            {
                replacement = new SemanticStatement.Assign(info.Local, info.Source, assign.Evidence);
            }

            return true;
        }

        return false;
    }

    private static bool TryWholeCopy(
        List<(string Name, SemanticExpression Source)> assigned,
        TypeKey owner,
        TypeKey? context,
        IValueTypePartLookup parts,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression source)
    {
        source = null!;
        var required = RequiredMembers(owner, context, parts);
        if (required.Count == 0 || assigned.Count < required.Count)
        {
            return false;
        }

        SemanticExpression? receiver = null;
        var seen = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
        foreach (var (name, value) in assigned)
        {
            var stem = MemberStem(name);
            if (!required.Contains(stem)
                || !TrySourceMember(value, name, definitions, out var fieldReceiver)
                || !HoldsOwner(ElementOf(fieldReceiver, definitions).Type, owner))
            {
                return false;
            }

            if (receiver is null)
            {
                receiver = fieldReceiver;
            }
            else if (!SameReceiver(ElementOf(receiver, definitions), ElementOf(fieldReceiver, definitions)))
            {
                return false;
            }

            seen.Add(stem);
        }

        if (receiver is null || seen.Count != required.Count)
        {
            return false;
        }

        source = receiver;
        return true;
    }

    /// <summary>
    /// 字段是从同一种值类型的一颗值（或指向它的引用）上读的。只看成员名不够：闭包类的 <c>idfa</c> / <c>adTrackingEnabled</c>
    /// 与 <c>AdvertisingStatus</c> 的 <c>Idfa</c> / <c>AdTrackingEnabled</c> 只差大小写，按名字认成整颗拷贝就把闭包对象交给了
    /// <c>SetResult</c>（g3 IdfaHelper.RequestAdvertisingId，静默错码）。
    /// </summary>
    private static bool HoldsOwner(TypeConstraint type, TypeKey owner) => type switch
    {
        TypeConstraint.ManagedValue { Type: var held } => TypeKey.SameDefinition(held, owner),
        TypeConstraint.ManagedByRef { Type: { } held } => TypeKey.SameDefinition(held, owner),
        _ => false
    };

    private static HashSet<string> RequiredMembers(
        TypeKey owner,
        TypeKey? context,
        IValueTypePartLookup parts)
    {
        var names = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
        for (var index = 0; index < 32; index++)
        {
            if (parts.FindInstanceFieldByLayoutIndex(owner, index, context) is not { } field)
            {
                break;
            }

            names.Add(MemberStem(field.Key.Name));
        }

        return names;
    }

    private static bool TrySourceMember(
        SemanticExpression value,
        string fieldName,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression receiver)
    {
        receiver = null!;
        var current = SemanticDefinitions.Deref(value, definitions);
        if (current is SemanticExpression.Field
            {
                IsStatic: false,
                Receiver: { } fieldReceiver,
                Key.Name: { } name
            }
            && SameMemberName(name, fieldName))
        {
            receiver = fieldReceiver;
            return true;
        }

        if (current is SemanticExpression.Call
            {
                Receiver: { } callReceiver,
                Arguments.Length: 0
            } call
            && SameMemberName(call.Method?.Name ?? call.DisplayName, fieldName))
        {
            receiver = callReceiver;
            return true;
        }

        return false;
    }

    private static bool IsReconstructionAssign(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> replacements) =>
        statement is SemanticStatement.Assign assign
        && (assign.Target is SemanticExpression.Local local && replacements.ContainsKey(local.Id)
            || assign.Target is SemanticExpression.Field
            {
                IsStatic: false,
                Receiver: SemanticExpression.Local receiver
            } && replacements.ContainsKey(receiver.Id));

    private static SemanticExpression Replace(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> replacements,
        ref int folded)
    {
        if (expression is SemanticExpression.Local local
            && replacements.TryGetValue(local.Id, out var source))
        {
            folded++;
            return source;
        }

        return expression;
    }

    private static bool IsDefaultValue(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "Default" or "Uninitialized",
            Arguments.Length: 0
        };

    private static string MemberStem(string name)
    {
        var current = name;
        if (current.StartsWith("get_", StringComparison.Ordinal)
            || current.StartsWith("set_", StringComparison.Ordinal))
        {
            current = current[4..];
        }

        if (current.StartsWith("m_", StringComparison.Ordinal))
        {
            current = current[2..];
        }
        else if (current.StartsWith('_'))
        {
            current = current[1..];
        }

        return current;
    }

    /// <summary>元素整颗读进了局部（<c>load_result = a[i, j]</c>）：经它读的字段和直接读 <c>a[i, j].x</c> 的是同一颗。</summary>
    private static SemanticExpression ElementOf(
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        receiver is SemanticExpression.Local local
        && definitions.TryGetValue(local.Id, out var definition)
        && definition is SemanticExpression.ArrayElement
            ? definition
            : receiver;

    private static bool SameReceiver(SemanticExpression left, SemanticExpression right) =>
        left is SemanticExpression.ArrayElement leftElement
            && right is SemanticExpression.ArrayElement rightElement
            && SameReceiver(leftElement.Array, rightElement.Array)
            && SameReceiver(leftElement.Index, rightElement.Index)
            && (leftElement.Second is null ? rightElement.Second is null : rightElement.Second is not null && SameReceiver(leftElement.Second, rightElement.Second))
        || left is SemanticExpression.Local leftLocal
            && right is SemanticExpression.Local rightLocal
            && leftLocal.Id == rightLocal.Id
        || left is SemanticExpression.Field leftField
            && right is SemanticExpression.Field rightField
            && leftField.Key == rightField.Key
            && leftField.IsStatic == rightField.IsStatic
            && (leftField.Receiver is { } leftReceiver
                && rightField.Receiver is { } rightReceiver
                    ? SameReceiver(leftReceiver, rightReceiver)
                    : leftField.Receiver is null && rightField.Receiver is null)
        || left is SemanticExpression.Parameter leftParam
            && right is SemanticExpression.Parameter rightParam
            && leftParam.Index == rightParam.Index;
}
