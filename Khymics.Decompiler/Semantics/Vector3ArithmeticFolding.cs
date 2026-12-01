using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record Vector3ArithmeticFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把按分量写回的 <c>v.x = a.x + b.x * t</c> / <c>v.y = …</c> / <c>v.z = …</c>
/// 收成一次 <c>v = a + b * t</c>。
///
/// Unity 的 <c>Ray.GetPoint</c> 就是 <c>origin + direction * distance</c>，il2cpp
/// 拆成 NEON 的 xy 打包加减再补标量 z。字段名必须是 <c>x</c>/<c>y</c>/<c>z</c>——
/// 这是 Vector3 的布局约定，不是某个游戏的字段。
/// </summary>
public static class Vector3ArithmeticFolding
{
    public static Vector3ArithmeticFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var next = RewriteBlock(block, definitions, ref folded);
            if (!ReferenceEquals(next, block))
            {
                rewritten[block.Id] = next;
            }
        }

        return folded == 0
            ? new Vector3ArithmeticFoldingResult(method, 0)
            : new Vector3ArithmeticFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static SemanticBlock RewriteBlock(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        var reachable = definitions.ToDictionary(entry => entry.Key, entry => entry.Value);
        var groups = new Dictionary<int, ComponentWrites>();
        var redundant = new HashSet<int>();
        var wholes = new Dictionary<int, (int Index, SemanticExpression Value)>();
        for (var index = 0; index < block.Statements.Length; index++)
        {
            var statement = block.Statements[index];
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                reachable[local.Id] = assign.Value;
            }

            if (statement is SemanticStatement.Assign
                {
                    Target: { } copied,
                    Value: { } whole
                }
                && copied is not SemanticExpression.Field)
            {
                wholes[ReceiverId(copied)] = (index, whole);
            }

            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field
                    {
                        Receiver: { } stored,
                        Key.Name: var copiedField
                    },
                    Value: { } copiedValue
                }
                && wholes.TryGetValue(ReceiverId(stored), out var prior)
                && TryComponent(copiedValue, copiedField, reachable, out var source)
                && Same(
                    SemanticDefinitions.Deref(prior.Value, reachable),
                    source))
            {
                redundant.Add(index);
                continue;
            }

            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field
                    {
                        Receiver: { } receiver,
                        Key.Name: var component
                    } field
                } written
                || component is not ("x" or "y" or "z")
                || !TryScaleAdd(
                    written.Value,
                    component,
                    reachable,
                    out var left,
                    out var right,
                    out var scale))
            {
                continue;
            }

            var key = ReceiverId(receiver);
            if (!groups.TryGetValue(key, out var group))
            {
                group = new ComponentWrites(receiver, field.Key.DeclaringType, written.Evidence);
                groups[key] = group;
            }

            if (!group.TryAdd(component, index, left, right, scale))
            {
                groups.Remove(key);
            }
        }

        var replacements = new List<(int First, HashSet<int> Drop, SemanticStatement Assign)>();
        foreach (var group in groups.Values)
        {
            if (!group.TryBuild(out var target, out var value, out var drop))
            {
                continue;
            }

            replacements.Add(
                (drop.Min(),
                    drop,
                    new SemanticStatement.Assign(target, value, group.Evidence)));
        }

        if (replacements.Count == 0 && redundant.Count == 0)
        {
            return block;
        }

        var dropped = replacements.SelectMany(item => item.Drop).ToHashSet();
        dropped.UnionWith(redundant);
        var byFirst = replacements.ToDictionary(item => item.First);
        var rebuilt = ImmutableArray.CreateBuilder<SemanticStatement>();
        for (var index = 0; index < block.Statements.Length; index++)
        {
            if (byFirst.TryGetValue(index, out var replacement))
            {
                rebuilt.Add(replacement.Assign);
                folded++;
                continue;
            }

            if (dropped.Contains(index))
            {
                if (redundant.Contains(index) && !byFirst.ContainsKey(index))
                {
                    folded++;
                }

                continue;
            }

            rebuilt.Add(block.Statements[index]);
        }

        return new SemanticBlock(block.Id, rebuilt.ToImmutable(), block.ExceptionSuccessors);
    }

    private static bool TryScaleAdd(
        SemanticExpression expression,
        string component,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression left,
        out SemanticExpression right,
        out SemanticExpression scale)
    {
        left = default!;
        right = default!;
        scale = default!;
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is not SemanticExpression.Binary { Operator: "+" or "+f" } add)
        {
            return false;
        }

        if (TryComponent(add.Left, component, definitions, out left)
            && TryScaledComponent(add.Right, component, definitions, out right, out scale))
        {
            return true;
        }

        if (TryComponent(add.Right, component, definitions, out left)
            && TryScaledComponent(add.Left, component, definitions, out right, out scale))
        {
            return true;
        }

        return false;
    }

    private static bool TryScaledComponent(
        SemanticExpression expression,
        string component,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression vector,
        out SemanticExpression scale)
    {
        vector = default!;
        scale = default!;
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is not SemanticExpression.Binary { Operator: "*" or "*f" } mul)
        {
            return false;
        }

        if (TryComponent(mul.Left, component, definitions, out vector)
            && IsScalar(mul.Right, definitions))
        {
            // 不要 Deref 成定义式：enter 常常是多块共用的局部，Deref 会变成
            // `(dotP - dotO) / vdot`，Same() 对不上另一条仍拿局部的分量。
            scale = mul.Right;
            return true;
        }

        if (TryComponent(mul.Right, component, definitions, out vector)
            && IsScalar(mul.Left, definitions))
        {
            scale = mul.Left;
            return true;
        }

        return false;
    }

    private static bool TryComponent(
        SemanticExpression expression,
        string component,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression receiver)
    {
        receiver = default!;
        if (SemanticDefinitions.Deref(expression, definitions) is not SemanticExpression.Field
            {
                Receiver: { } value,
                Key.Name: { } name
            }
            || name != component)
        {
            return false;
        }

        receiver = SemanticDefinitions.Deref(value, definitions);
        return true;
    }

    private static bool IsScalar(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        return current.Type is TypeConstraint.Float or TypeConstraint.Integer
            || current is SemanticExpression.Local or SemanticExpression.Parameter
                or SemanticExpression.Constant;
    }

    private static int ReceiverId(SemanticExpression receiver) =>
        receiver switch
        {
            SemanticExpression.Local local => local.Id,
            SemanticExpression.Parameter parameter => -2 - parameter.Index,
            _ => receiver.GetHashCode()
        };

    private static bool Same(
        SemanticExpression left,
        SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                first.Key.Name == second.Key.Name
                && first.IsStatic == second.IsStatic
                && (first.Receiver is null && second.Receiver is null
                    || first.Receiver is { } leftReceiver
                    && second.Receiver is { } rightReceiver
                    && Same(leftReceiver, rightReceiver)),
            (SemanticExpression.Constant first, SemanticExpression.Constant second) =>
                Equals(first.Value, second.Value),
            (SemanticExpression.Call first, SemanticExpression.Call second) =>
                first.DisplayName == second.DisplayName
                && CallArguments(first).Length == CallArguments(second).Length
                && (first.Receiver is null && second.Receiver is null
                    || first.Receiver is { } leftReceiver
                    && second.Receiver is { } rightReceiver
                    && Same(leftReceiver, rightReceiver))
                && CallArguments(first).Zip(CallArguments(second), Same).All(same => same),
            (SemanticExpression.Binary first, SemanticExpression.Binary second) =>
                first.Operator == second.Operator
                && Same(first.Left, second.Left)
                && Same(first.Right, second.Right),
            (SemanticExpression.Unary first, SemanticExpression.Unary second) =>
                first.Operator == second.Operator
                && Same(first.Operand, second.Operand),
            (SemanticExpression.Call getter, SemanticExpression.Field field)
                when IsGetter(getter.DisplayName, field.Key.Name) =>
                getter.Receiver is { } getReceiver
                && field.Receiver is { } fieldReceiver
                && Same(getReceiver, fieldReceiver)
                || getter.Receiver is null && field.Receiver is null && field.IsStatic,
            (SemanticExpression.Field field, SemanticExpression.Call getter)
                when IsGetter(getter.DisplayName, field.Key.Name) =>
                getter.Receiver is { } getReceiver
                && field.Receiver is { } fieldReceiver
                && Same(getReceiver, fieldReceiver)
                || getter.Receiver is null && field.Receiver is null && field.IsStatic,
            _ => false
        };

    private static ImmutableArray<SemanticExpression> CallArguments(SemanticExpression.Call call) =>
        call.Arguments.IsDefault ? [] : call.Arguments;

    private static bool IsGetter(string displayName, string field) =>
        displayName.Equals(field, StringComparison.Ordinal)
        || displayName.Equals("get_" + field, StringComparison.Ordinal);

    private sealed class ComponentWrites(
        SemanticExpression receiver,
        TypeKey type,
        EvidenceSet evidence)
    {
        private readonly Dictionary<string, Write> _writes = new(StringComparer.Ordinal);

        public EvidenceSet Evidence { get; } = evidence;

        public bool TryAdd(
            string component,
            int index,
            SemanticExpression left,
            SemanticExpression right,
            SemanticExpression scale)
        {
            if (_writes.ContainsKey(component)
                || _writes.Count > 0
                    && _writes.Values.Any(write =>
                        !Same(write.Left, left)
                        || !Same(write.Right, right)
                        || !Same(write.Scale, scale)))
            {
                return false;
            }

            _writes[component] = new Write(index, left, right, scale);
            return true;
        }

        public bool TryBuild(
            out SemanticExpression target,
            out SemanticExpression value,
            out HashSet<int> drop)
        {
            target = default!;
            value = default!;
            drop = [];
            if (!_writes.ContainsKey("x")
                || !_writes.ContainsKey("y")
                || !_writes.ContainsKey("z"))
            {
                return false;
            }

            var sample = _writes["x"];
            if (_writes.Values.Any(write =>
                    !Same(write.Left, sample.Left)
                    || !Same(write.Right, sample.Right)
                    || !Same(write.Scale, sample.Scale)))
            {
                return false;
            }

            var vector = new TypeConstraint.ManagedValue(type, Evidence);
            target = receiver;
            value = new SemanticExpression.Binary(
                "+f",
                sample.Left,
                new SemanticExpression.Binary(
                    "*f",
                    sample.Right,
                    sample.Scale,
                    vector,
                    Evidence),
                vector,
                Evidence);
            drop = _writes.Values.Select(write => write.Index).ToHashSet();
            return true;
        }

        private sealed record Write(
            int Index,
            SemanticExpression Left,
            SemanticExpression Right,
            SemanticExpression Scale);
    }
}
